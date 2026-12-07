#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <intrin.h>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U = uint64_t;
using Clock = chrono::steady_clock;
int a[42];
unordered_set<string> grids;
bool stop = false;
Clock::time_point until;
#include <random>
struct Goal {
  int end;
  U value, mask, tog;
  int trim, minx;
};
struct Round {
  U data;
  int head;
  int N;
  vector<Goal> g;
  U spans;
  U mask;
  int used;
};
vector<Round> rounds1;
static const U odd = 0xaaaaaaaaaaaaaaaaULL;
inline bool solved(const Round &r, U w, int x) {
  if (!(r.spans >> x & 1))
    return false;
  for (const auto &g : r.g)
    if (g.end == x) {
      auto d0 = w ^ g.value;
      if (d0 & ~g.mask & ((U(1) << g.trim) - 1))
        continue;
      if ((((w ^ (w >> 1)) & g.tog)) != g.tog)
        continue;
      U tail = w >> g.trim;
      if (tail >> ((g.minx - 1) * 2) == 0 || (tail & odd))
        continue;
      U z = 3 * tail + 1;
      if (!(z & (z - 1)))
        return true;
    }
  return false;
}
int extraLimit = 32;
inline int sim(const Round &r, U &seen) {
  int q = 0, x = r.head;
  U w = r.data;
  for (int t = 1; t <= r.used + extraLimit; t++) {
    int j = 2 * q + int(w >> x & 1), v = a[j];
    seen |= U(1) << j;
    if (v < 4)
      return -1;
    w ^= U((j & 1) ^ (v >> 1 & 1)) << x;
    q = v / 4 - 1;
    x += 2 * (v & 1) - 1;
    if (x < 0 || x > 63)
      return -1;
    if (!q && solved(r, w, x))
      return t;
  }
  return -1;
}
int pick(U mask) {
  unsigned long i;
  _BitScanForward64(&i, mask);
  return i;
}
ofstream result;
long long calls = 0, limit = 1350000000LL, witness = 0;
int base[42];
int plans[42][85];
int eache[5] = {};
void emit(U seen, int nedit) {
  if (__popcnt64(seen) >= 42)
    return;
  string key;
  for (int i = 0; i < 42; i++)
    key += char(seen >> i & 1 ? a[i] : -1);
  if (!grids.insert(key).second)
    return;
  ++witness;
  eache[nedit]++;
  result << 21 << " " << nedit << " " << __popcnt64(seen) << " ";
  for (int i = 0; i < 42; i++)
    result << (seen >> i & 1 ? a[i] : -1) << " ";
  result << '\n';
  if (witness >= 30000)
    stop = 1;
}
void walkedits(U changed, U banned, int depth, int cost) {
  if (stop)
    return;
  if (!(++calls & 65535) && (calls > limit || Clock::now() > until)) {
    stop = 1;
    return;
  }
  U seen = 0, err = 0, bad = 0;
  int errors = 0, distinct = 0, how = 0;
  for (const auto &r : rounds1) {
    if (!(changed & r.mask)) {
      seen |= r.mask;
      continue;
    }
    U touched = 0;
    int h = sim(r, touched);
    if (h >= 1) {
      seen |= touched;
      continue;
    }
    if (!depth)
      return;
    U options = touched & ~(changed | banned);
    if (!options)
      return;
    if (!(bad & options)) {
      bad |= options;
      if (++distinct > depth)
        return;
    }
    if (depth == 1) {
      if (!err)
        err = options;
      else if (!(err &= options))
        return;
    } else if (!err || __popcnt64(options) < __popcnt64(err))
      err = options;
    if (++errors >= 12)
      break;
    if (++how >= 15)
      break;
  }
  if (!errors) {
    emit(seen, cost);
    if (!depth)
      return;
    err = seen & ~(changed | banned);
  }
  while (err && !stop) {
    int j = pick(err), old = a[j];
    err &= err - 1;
    for (int b = 0; b < 85 && !stop; b++) {
      int v = plans[j][b];
      if (v == old)
        continue;
      a[j] = v;
      walkedits(changed | (U(1) << j), banned, depth - 1, cost + 1);
    }
    a[j] = old;
    banned |= U(1) << j;
  }
}
int main(int ac, char **av) {
  if (ac < 5)
    return 1;
  ifstream input(av[1]);
  for (int &v : a) {
    input >> v;
    if (v < 4)
      v = 3;
  }
  copy(a, a + 42, base);
  ifstream f("local_cases.dat");
  Round r;
  int idx1 = 0;
  while (f >> r.data >> r.head >> r.N) {
    r.spans = 0;
    r.g.clear();
    r.used = 3000;
    r.mask = 0;
    for (int p = 0; p < r.N; p++) {
      Goal g;
      f >> g.end >> g.value >> g.mask >> g.tog >> g.trim >> g.minx;
      r.spans |= U(1) << g.end;
      r.g.push_back(g);
    }
    int h = sim(r, r.mask);
    if (h < 0) {
      cout << "failed reference case " << idx1 << endl;
      return 2;
    }
    r.used = h;
    rounds1.push_back(r);
    idx1++;
  }
  sort(rounds1.begin(), rounds1.end(),
       [](auto &x, auto &y) { return x.used < y.used; });
  U cov = 0;
  for (auto &r : rounds1)
    cov |= r.mask;
  cout << "tests " << rounds1.size() << " actions " << __popcnt64(cov)
       << " mask " << cov << endl;
  if (rounds1.empty())
    return 2;
  int d = atoi(av[3]);
  if (d < 0 || d > 4)
    return 2;
  until = Clock::now() + chrono::seconds(atoi(av[4]));
  result.open(av[2]);
  mt19937 rng(ac > 5 ? atoi(av[5]) : 0);
  for (auto &z : plans) {
    for (int j = 0; j < 85; j++)
      z[j] = j + 3;
    if (ac > 5)
      shuffle(z, z + 85, rng);
  }
  if (ac > 7) {
    for (int j = atoi(av[6]); j < atoi(av[7]) && !stop; j++) {
      for (int v = 3; v <= 87 && !stop; v++)
        if (v != base[j]) {
          a[j] = v;
          walkedits(1ULL << j, (1ULL << j) - 1, d - 1, 1);
        }
      a[j] = base[j];
      cout << j << " complete " << !stop << " visits " << calls << " viable "
           << witness << endl;
    }
  } else
    walkedits(0, 0, d, 0);
  cout << "visited " << calls << " witnesses " << witness << " stopped " << stop
       << " by change count";
  for (auto v : eache)
    cout << " " << v;
  cout << endl;
}
