"""Run inside an unpacked valve bundle, with Python 3.11+ and Coq 8.20.1.
No network, global installation, cached .vo files or upstream tree required.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile
import os
import re

def digest(data):
    return sha256(data).hexdigest()

def sources(root):
    raw=(root/'patched.sha256').read_bytes()
    files={}
    for line in raw.decode('ascii').splitlines():
        value,rel=line.split()
        if not re.fullmatch('[A-Za-z0-9_]+/[A-Za-z0-9_]+[.]v',rel) or rel in files:
            raise ValueError(rel)
        data=(root/rel).read_bytes()
        if digest(data)!=value:raise ValueError('source hash mismatch '+rel)
        files[rel]=data
    if len(files)!=156 or list(files)[-1]!='Valve/Results.v':raise ValueError('file list')
    print(digest(raw),len(files),'sources',flush=True)
    return files

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sources-only',action='store_true',help='Only check the source manifest.')
    p.add_argument('--source',type=Path,default=Path(__file__).resolve().parent)
    p.add_argument('--output',type=Path,help='New work directory. The default is a temporary folder left in place.')
    args=p.parse_args()
    fs=sources(args.source)
    if args.sources_only:return
    if args.output is None:work=Path(tempfile.mkdtemp(prefix='valve_'))
    else:
        work=args.output.resolve()
        work.mkdir(parents=True,exist_ok=False)
    print(work,flush=True)
    os.environ.pop('COQPATH',None)
    def call(name,*cmd):
        dest=work/(name+'.log')
        with dest.open('wb') as fp:
            result=subprocess.run(list(cmd),stdout=fp,stderr=subprocess.STDOUT,cwd=work)
        if result.returncode!=0:
            print(dest.read_bytes()[-3000:].decode(errors='replace'),file=sys.stderr)
            raise RuntimeError(str(dest))
        return dest
    version=call('version','coqc','--version').read_bytes()
    if b'8.20.1' not in version:raise RuntimeError(version)
    paths=[]
    for name in sorted({f.split('/')[0] for f in fs}):
        (work/name).mkdir()
        paths+=['-Q',name,name]
    closed=0
    for i,(name,data) in enumerate(fs.items(),1):
        (work/name).write_bytes(data)
        key=name[:-2].replace('/','.')
        if i%10==1 or i==len(fs):print(i,key,flush=True)
        path=call(key,'coqc','-q',*paths,name)
        if name.startswith(('Beyond/', 'Cascade/', 'Coil/', 'Flare/', 'Higher/', 'Horn/', 'Jet/', 'Jump/', 'L13/', 'L14/', 'Loom/', 'Shuttle/', 'Spool/', 'Summit/', 'Twelve/', 'Valve/', 'W13/', 'W14/', 'Weave/', 'Wide/', 'Wiki/')):
            text=path.read_bytes()
            n=len(re.findall(rb'(?m)^\s*Print Assumptions\s+[\w.]+\.',data))
            if b'Axioms:' in text or n!=text.count(b'Closed under the global context'):
                raise RuntimeError('unexpected assumptions '+key)
            closed+=n
    if closed!=456:raise RuntimeError(closed)
    print(closed,'closed checks. Starting coqchk.',flush=True)
    chk=call('kernel','coqchk','-bytecode-compiler','yes',*paths,'Valve.Results')
    log=chk.read_bytes()
    if b'Modules were successfully checked' not in log[-240:] or b'Valve.Results.valve' not in log:
        raise RuntimeError('unexpected kernel log')
    print((work/'Valve.Results.log').read_text(encoding='utf8')[-2000:])
    print('Verified Valve.Results.valve',work,flush=True)
if __name__=='__main__':main()
