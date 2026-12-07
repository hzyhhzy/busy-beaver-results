// Restore every entry not touched by the one-round tests.  The only
// normalization on a halt is 1RZ.  Use the exact same blank test as edit2.
#define ONLY_BOOT
#include "edit2.cpp"
#undef ONLY_BOOT

void complete(int start, int cost, int halts) {
  if (stop || cost > 3 || halts > 1)
    return;
  while (start < 42 && a[start] != -1)
    start++;
  if (start < 42) {
    for (int v = 3; v < 88; v++) {
      if (cost == 3 && v != base[start])
        continue;
      a[start] = v;
      complete(start + 1, cost + (v != base[start]), halts + (v == 3));
    }
    a[start] = -1;
    return;
  }
  if (halts != 1)
    return;
  string key;
  for (int v : a)
    key += char(v);
  if (!grids.insert(key).second)
    return;
  if (grids.size() > 2000000 || Clock::now() > until) {
    stop = true;
    return;
  }
  int n = 0;
  for (int st = 0; st < 21; st++) {
    ++attempt;
    int z = boot(st, N);
    if (z < 0)
      continue;
    if (!n++)
      ++active;
    ++good;
    fwd << cost << " " << st << " " << z << " -1 -1 |";
    for (int v : a)
      fwd << " " << v;
    fwd << "\n";
  }
}
int main(int ac, char **av) {
  if (ac < 6)
    return 1;
  ifstream input(av[1]);
  for (int &v : base)
    if (!(input >> v))
      return 1;
  N = atoi(av[3]);
  if (N < 1 || N > 19000)
    return 1;
  fwd.open(av[2]);
  if (!fwd)
    return 1;
  until = Clock::now() + chrono::seconds(atoi(av[4]));
  int rows = 0;
  for (int i = 5; i < ac && !stop; i++) {
    ifstream f(av[i]);
    if (!f)
      return 1;
    int k, m, l;
    while (!stop && f >> k >> m >> l) {
      if (k != 21)
        return 2;
      int cost = 0, halting = 0;
      for (int j = 0; j < 42; j++) {
        if (!(f >> a[j]))
          return 3;
        if (a[j] == -1)
          continue;
        cost += a[j] != base[j];
        halting += a[j] == 3;
      }
      rows++;
      complete(0, cost, halting);
    }
  }
  cout << rows << " partials, " << grids.size() << " tables, " << attempt
       << " attempted starts, " << good << " hits over " << active
       << " tables. stopped=" << stop << endl;
  return stop ? 4 : 0;
}
