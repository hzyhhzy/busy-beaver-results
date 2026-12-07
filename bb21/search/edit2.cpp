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

int base[42], N;
long long ntests = 0, npass = 0, attempt = 0, good = 0, active = 0;
ofstream fwd;
int tape[40064];
const int mid = 20020;

int boot(int state, int L) {
  int q = state, x = mid, low = x, high = x, ones = 0;
  int goal[18] = {2, 2, 3, 2, 3, 1, 3, 1, 3, 1, 3, 1, 3, 3, 1, 0, 2, 2};
  int drift = 0, res = -1;
  for (int j = 0; j <= L; j++) {
    if (q == 0 && ones == 26 && tape[x + 3] && tape[x + 5] && !tape[x + 1] &&
        !tape[x + 2] && tape[x - 33] && tape[x - 32]) {
      int i = 0;
      for (; i < 18; i++) {
        int p = x - 29 + 2 * i, z = tape[p] * 2 + tape[p + 1];
        if (z != goal[i] &&
            !(goal[i] < 3 && goal[i] > 0 && i < 15 && (z == 1 || z == 2)))
          break;
      }
      if (i == 18) {
        res = j;
        break;
      }
    }
    // On 21 consecutive never-visited cells moving outwards, any
    // additional fresh-cell continuation repeats a zero-input state.
    if (x < low || x > high) {
      low = min(low, x);
      high = max(high, x);
      if (++drift > 22)
        break;
    } else
      drift = 0;
    int z = a[2 * q + tape[x]];
    if (z == 3)
      break;
    int w = z / 2 & 1;
    ones += w - tape[x];
    tape[x] = w;
    x += 2 * (z & 1) - 1;
    q = z / 4 - 1;
  }
  fill(tape + low, tape + high + 1, 0);
  return res;
}
void test(int k, int i, int j) {
  ntests++;
  if (!(ntests & 16383) && Clock::now() > until) {
    stop = true;
    return;
  }
  U change = (U(1) << i) | (U(1) << j);
  for (auto &r : rounds1)
    if (r.mask & change) {
      U v = 0;
      if (sim(r, v) < 0)
        return;
    }
  npass++;
  int ct = 0;
  for (int state = 0; state < 21; state++) {
    ++attempt;
    int z = boot(state, N);
    if (z < 0)
      continue;
    if (!ct++)
      ++active;
    ++good;
    fwd << k << " " << state << " " << z << " " << i << " " << j << " |";
    for (int v : a)
      fwd << " " << v;
    fwd << "\n";
  }
}
#ifndef ONLY_BOOT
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

  if (base[41] != 3)
    return 1;
  N = atoi(av[3]);
  if (N > 19000 || N < 1)
    return 1;
  until = Clock::now() + chrono::seconds(atoi(av[4]));
  fwd.open(av[2]);
  test(0, 0, 0);
  for (int i = 0; i < 41 && !stop; i++) {
    for (int v = 3; v < 88 && !stop; v++)
      if (v != base[i]) {
        a[i] = v;
        if (v >= 4)
          test(1, i, i);
        for (int j = v == 3 ? 41 : i + 1; j <= (v == 3 ? 41 : 40) && !stop;
             j++) {
          for (int k = 4; k < 88 && !stop; k++)
            if (k != base[j]) {
              a[j] = k;
              test(2, i, j);
            }
          a[j] = base[j];
        }
      }
    a[i] = base[i];
  }
  cout << ntests << " tables including baseline, " << npass
       << " passed all cases, " << attempt << " attempted starts, " << good
       << " hits over " << active << " tables. stopped=" << stop << "\n";
  return stop ? 4 : 0;
}

#endif
