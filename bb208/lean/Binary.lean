import Std

/-! The binary Busy Beaver convention used here. The scanned square is
    the low bit of the right stack. Both stacks are extended with zeros
    indefinitely. The initial state is zero. A transition to a state at
    least n halts, and that last transition counts. -/
set_option autoImplicit false
namespace BBZ.Binary

structure Cfg where
  q : Nat
  l : Nat
  r : Nat
  deriving DecidableEq, Repr

def blank : Cfg := ⟨0,0,0⟩
def push (b w : Nat) := 2*w+b

/-- A program consists of 2n little-endian slots. Low bit = write,
    next bit = move right, remaining bits = next state, with n for halt.
    All standard n-state tables fit, since n < 2^(log2 n+1). -/
def width (n : Nat) := n.log2+3
def limit (n : Nat) := 2^(width n * (2*n))
def slotAt (n p q b : Nat) := (p >>> (width n * (2*q+b))) % (2^(width n))
def leftView (q l r : Nat) : Cfg := ⟨q,l/2,push (l%2) r⟩
def act (o l r : Nat) : Cfg :=
  if o/2%2 = 1 then ⟨o/4,push (o%2) l,r⟩ else leftView (o/4) l (push (o%2) r)
def tick (n p : Nat) (s : Cfg) : Cfg :=
  act (slotAt n p s.q (s.r % 2)) s.l (s.r/2)

inductive Trace (n p : Nat) : Cfg → Cfg → Nat → Prop where
  | nil {a} : Trace n p a a 0
  | next {a b t} (live : a.q < n) (rest : Trace n p (tick n p a) b t) :
      Trace n p a b (t+1)

def Stops (n p : Nat) (a : Cfg) (t : Nat) := ∃ b, Trace n p a b t ∧ n ≤ b.q
def Halts (n p t : Nat) := Stops n p blank t

variable {n p t u : Nat} {a b c : Cfg}

theorem Trace.chain (ab : Trace n p a b t) (bc : Trace n p b c u) :
    Trace n p a c (t+u) := by
  induction ab with
  | nil => rw [Nat.zero_add]; exact bc
  | next live _ ih => rw [Nat.succ_add]; exact .next live (ih bc)

theorem Trace.one (live : a.q < n) (h : tick n p a = b) :
    Trace n p a b 1 := by subst b; exact .next live .nil

theorem Trace.unique (r : Trace n p a b t) (l : n ≤ b.q)
    (s : Trace n p a c u) (h : n ≤ c.q) : t = u := by
  induction r generalizing u with
  | nil =>
    cases s with
    | nil => rfl
    | next g _ => exact False.elim (Nat.not_lt_of_le l g)
  | next f _ ih =>
    cases s with
    | nil => exact False.elim (Nat.not_lt_of_le h f)
    | next _ z => exact congrArg Nat.succ (ih l z)

theorem Stops.unique (h : Stops n p a t) (g : Stops n p a u) : t = u := by
  obtain ⟨_,r,b⟩ := h
  obtain ⟨_,s,c⟩ := g
  exact r.unique b s c

noncomputable section
open Classical
def duration (n p : Nat) : Nat :=
  if h : ∃ t, Halts n p t then h.choose else 0
def maximum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => max (maximum f k) (f k)
def BB (n : Nat) := maximum (duration n) (limit n)

theorem maximum_ge (f : Nat → Nat) (lt : p < n) : f p ≤ maximum f n := by
  induction n with
  | zero => cases lt
  | succ k ih =>
    rw [maximum]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|h
    · exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_left _ _)

theorem BB_ge (hp : p < limit n) (h : Halts n p t) : t ≤ BB n := by
  have z : ∃ t, Halts n p t := ⟨t,h⟩
  have d : duration n p = t := by rw [duration,dif_pos z]; exact Stops.unique z.choose_spec h
  exact d ▸ maximum_ge (duration n) hp

end

theorem push_mod {v r} (h : v < 2) : push v r % 2 = v := by
  unfold push; omega
theorem push_div {v r} (h : v < 2) : push v r / 2 = r := by
  unfold push; omega
theorem push_split (w) : push (w%2) (w/2) = w := by unfold push; omega

end BBZ.Binary
