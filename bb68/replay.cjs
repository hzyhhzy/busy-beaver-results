'use strict';

// Replay a bounded prefix of the 68-state binary table on a blank tape.
const fs = require('node:fs');
const path = require('node:path');
const read = name => fs.readFileSync(path.join(__dirname, name), 'utf8');
const cfg = JSON.parse(read('certificate.json'));
const selected = cfg.table;
const positiveCuts = process.argv[2] === undefined ? cfg.rounds : Number(process.argv[2]);
if (!Number.isInteger(positiveCuts) || positiveCuts < 0 || positiveCuts > cfg.rounds) {
    throw Error('Choose 0 to ' + cfg.rounds + ' positive cuts.');
}
const flips = new Map(Object.entries(cfg.masks).map(([q, positions]) => [q, new Set(positions)]));
const flip = (q, index) => Number(flips.get(q)?.has(index) || false);
const named = new Map();
for (const line of read('kernel.txt').trim().split(/\r?\n/)) {
    const [q, b, w, d, target] = line.trim().split(/\s+/);
    named.set(q + ' ' + b, [Number(w), d === 'R' ? 1 : -1, target]);
}
const numeric = read(selected).trim().split(/\r?\n/).map((line, i) => {
    const [q, ...ops] = line.trim().split(/\s+/);
    if (Number(q) !== i || ops.length !== 2) throw Error('malformed binary table');
    return ops.map(op => [+op[0], op[1] === 'R' ? 1 : -1, op.slice(2) === 'H' ? -1 : +op.slice(2)]);
});
const names = [cfg.start];
const image = [0];
const ids = new Map([[cfg.start, 0]]);
const raw = [];
for (let i = 0; i < names.length; i++) {
    const row = [];
    for (let b = 0; b < 2; b++) {
        const op = named.get(names[i] + ' ' + b);
        if (!op) { row.push(-1); continue; }
        const [w, d, target] = op;
        const [write, dir, dest] = numeric[image[i]][b ^ flip(names[i], 0)];
        if ((w ^ flip(target, -d)) !== write || d !== dir) throw Error('transition mismatch');
        if (target === 'halt') {
            if (dest !== -1) throw Error('inconsistent halt');
            row.push(-1); continue;
        }
        if (!ids.has(target)) {
            ids.set(target, names.length); names.push(target); image.push(dest);
        }
        const j = ids.get(target);
        if (dest < 0 || image[j] !== dest) throw Error('inconsistent state mapping');
        row.push(j);
    }
    raw.push(...row);
}
const nextNamed = Int16Array.from(raw);
const flat = numeric.flat();
const write = Uint8Array.from(flat.map(op => op[0]));
const dir = Int8Array.from(flat.map(op => op[1]));
const next = Int16Array.from(flat.map(op => op[2]));
const tape = new Uint8Array(1 << 21);
const goal = ids.get('next_field');
const deadline = Date.now()+60000;
const inverted = Uint8Array.from(names.map(q => flip(q, 0)));
let head = tape.length >> 1, q = 0, n = 0, steps = 0, low = head, high = head;
function step() {
    if ((steps & 1048575) === 0 && (steps > 20000000 || Date.now() > deadline)) {
        throw Error('startup simulation budget exhausted');
    }
    const bit = tape[head], index = 2*q+bit;
    tape[head] = write[index]; head += dir[index]; q = next[index];
    n = nextNamed[2*n+(bit ^ inverted[n])]; steps++;
    if (head < low) low = head;
    if (head > high) high = head;
    if (n < 0 || q < 0 || n === undefined || head < 0 || head >= tape.length) {
        throw Error('unexpected exit during startup');
    }
}
while (n !== goal) step();
if (q !== image[goal]) throw Error('entry-state mismatch');
const {H, Kphysical: k} = cfg;
for (let i = 0; i < tape.length; i++) {
    const offset = i-head;
    const expected = offset >= 0 && offset < H*(k+1)-1 && offset % (k+1) < k;
    if (tape[i] !== Number(expected)) throw Error('rectangle mismatch at ' + offset);
}
if (steps !== 4255) throw Error('Unexpected startup length');
console.log(steps+' ordinary moves from the blank tape; '+H+' fields of width '+k+' verified.');
if (positiveCuts) {
    if (!Number.isSafeInteger(H) || H > 1000 || !Number.isSafeInteger(k)) throw Error('Seed too large for numerical cuts');
    const zero = cfg.null, bias = cfg.bias, threshold = cfg.threshold;
    const stride = k-bias;
    let slot = stride+H-1;
    let fields = Array(H).fill(k), cuts = 0, nullable = 0;
    while (cuts < positiveCuts) {
        const [tip, ...tail] = fields;
        if (tip === zero) { fields = tail; nullable++; slot--; }
        else {
            const d = tip-bias;
            while (tail.length < d+1) tail.push(zero);
            const newFields = tail.slice(0,d).map((v,i) => v+(v >= threshold+d-1-i ? d : 0));
            fields = newFields.slice(1).concat(tail);
            slot += d-2;
            cuts++;
        }
        do step(); while (n !== goal);
        if (q !== image[goal] || (flips.get('next_field')?.size || 0) !== 0) throw Error('Cut-state mismatch');
        let pos = head;
        for (let i=low; i<head; i++) if (tape[i] !== 0) throw Error('Prefix outside the simulated word');
        for (const width of fields) {
            for (let i=0; i<width; i++,pos++) if (tape[pos] !== 1) throw Error('Field mismatch');
            if (tape[pos++] !== 0) throw Error('Separator mismatch');
        }
        for (;pos<=high;pos++) if (tape[pos] !== 0) throw Error('Nonempty tape beyond the data');
    }
    console.log(cuts+' positive cuts and '+nullable+' empty-slot deletions; every field checked after every operation; '+steps+' total ordinary moves.');
    if (positiveCuts === cfg.rounds && cfg.witness) {
        if (steps !== 15276275 || nullable !== 9) throw Error('Unexpected witness trace length');
        const columns = Array.from({length: Math.floor(slot/stride)+1}, () => []);
        for (let i=0; i<fields.length; i++) {
            if (fields[i] === zero) continue;
            const pos = slot-i, span = fields[i]-bias;
            if (pos < span || span % stride !== 0) throw Error('Malformed raw pointer');
            columns[Math.floor(pos/stride)][pos%stride] = Math.floor((pos-span)/stride);
        }
        const f = cfg.witness, x = cfg.x;
        if (f.length !== x+4 || f.at(-1) !== columns.length-1) throw Error('Witness endpoint mismatch');
        const parents = [[], [0], [1,1], Array(x+2).fill(2)];
        for (let i=4; i<x+4; i++) parents.push([i-1]);
        for (let i=0;i<f.length;i++) {
            if (i && f[i-1] >= f[i]) throw Error('Witness is not increasing');
            for (let row=0;row<parents[i].length;row++) {
                const goal = f[parents[i][row]];
                let col = f[i];
                while (col > goal) {
                    const prev = columns[col][row];
                    if (!(prev >= 0 && prev < col)) throw Error('Missing same-row parent in physical output');
                    col = prev;
                }
                if (col !== goal) throw Error('Physical output misses a witness ancestor');
            }
        }
        console.log(columns.length+' physical columns and all ancestor edges of the '+f.length+'-column FGH witness verified.');
    }
}
