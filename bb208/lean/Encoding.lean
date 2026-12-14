import Copy
import Driver

/-! Interpretation of head configurations as binary tapes. An environment
    cell stores the old environment first, then the newest binding. -/
set_option autoImplicit false
namespace BBZ.Encoding
open Binary Binary.Letter

def term : Head.E → Word
  | .var j => index j
  | .lam p => [o,o,z,z] ++ term p
  | .ap p q => [o,o,o,z,z] ++ term p ++ term q

theorem idx_tree (n) : Tree (index n) := by
  induction n with
  | zero => exact Tree.leaf.fork Tree.leaf
  | succ k ih => exact Tree.leaf.fork ih

theorem term_tree (t) : Tree (term t) := by
  induction t with
  | var n => exact idx_tree n
  | lam p ih => exact (Tree.leaf.fork Tree.leaf).fork ih
  | ap p q a b => exact ((Tree.leaf.fork Tree.leaf).fork a).fork b

theorem term_branch (t) : Branch (term t) := by
  apply (term_tree t).branch
  cases t <;> simp [term,index,pairs]

def stow : List Word → Word
  | [] => [z]
  | a::as => o :: (stow as ++ a)
def cloak : Head.Cl → Word
  | .mark => [z]
  | .close t e => [o] ++ term t ++ stow (e.map cloak)

def env (e : Head.Env) := stow (e.map cloak)
def stack (s : Head.Stack) := s.flatMap cloak

@[simp] theorem env_nil : env [] = [z] := rfl
@[simp] theorem env_cons (x e) : env (x::e) = [o]++env e++cloak x := rfl
@[simp] theorem stack_nil : stack [] = [] := rfl
@[simp] theorem stack_cons (x s) : stack (x::s) = cloak x ++ stack s := rfl
@[simp] theorem cloak_mark : cloak .mark = [z] := by rw [cloak]
@[simp] theorem cloak_close (t e) :
    cloak (.close t e) = [o] ++ term t ++ env e := by rw [cloak]; rfl

theorem stow_tree {as : List Word} (h : ∀ u ∈ as, Tree u) : Tree (stow as) := by
  induction as with
  | nil => exact .leaf
  | cons x xs ih => exact (ih (fun u hu => h u (.tail _ hu))).fork (h x (.head _))

theorem cloak_tree (a : Head.Cl) : Tree (cloak a) := by
  cases a with
  | mark => rw [cloak_mark]; exact .leaf
  | close t e =>
    rw [cloak_close]
    apply (term_tree t).fork
    apply stow_tree
    intro u h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact cloak_tree b
termination_by sizeOf a
decreasing_by
  have := List.sizeOf_lt_of_mem hb
  simp_wf; omega

theorem env_tree (e) : Tree (env e) := by
  apply stow_tree
  intro u h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  exact cloak_tree b

theorem stack_tail (s) : Tail (stack s) := by
  induction s with
  | nil => exact .inl rfl
  | cons x xs ih => exact (cloak_tree x).tail.cat ih

/-- For a marker, include the extra dispatch zero immediately before it. -/
def present : Head.Cl → Head.Stack → Word
  | .mark,s => [z,z]++stack s
  | .close t e,s => term t++env e++stack s

def start (u : Word) := atPort D0 [] u
def initialWord := term Head.program ++ [z,z,z]

theorem stacks_ok {c s n} (a : Head.Runs c s n) : Finish (start (present c s)) n := by
  induction a with
  | zero => exact Win.D0_zzd [] []
  | @next x d step ih =>
    cases x with
    | mark =>
      cases step
      simp only [present,stack_cons,stack_nil,cloak_mark]
      exact Win.D0_zzzd [] []
    | close t e =>
      simp only [present,stack_cons,stack_nil,cloak_close,List.append_nil,
        List.cons_append,List.nil_append,start] at ih ⊢
      exact (Win.D0_zzo [] (term t++env e)).ends ih
  | @hit e x s d h ih =>
    simp only [present,term,env_cons,index,pairs,start]
    apply Via.ends _ ih
    unfold start
    walk (dispatch (env_tree e) ((cloak_tree x).tail.cat (stack_tail s)))
    cases x with
    | mark => rw [cloak_mark,present]; arrive
    | close t e =>
      rw [cloak_close,present]
      window (Win.D0_zo [] (term t++env e++stack s))
      arrive
  | @miss e x s d j h ih =>
    apply Via.ends _ ih
    simp only [present,term,env_cons,start]
    walk (skipClosure (env_tree e) (cloak_tree x) (stack_tail s) j)
    arrive
  | @lam e x s d t h ih =>
    apply Via.ends _ ih
    simp only [present,term,env_cons,stack_cons,start]
    walk (bindClosure (term_tree t) (env e++cloak x++stack s))
    arrive
  | @ap e s d p q h ih =>
    apply Via.ends _ ih
    simp only [present,term,stack_cons,cloak_close,start]
    walk (application (term_branch p) (term_branch q) (env_tree e) (stack_tail s))
    arrive

theorem evaluator : Finish (start initialWord) (iter D 4 256) := by
  have h := stacks_ok Head.program_runs
  simpa only [present,env_nil,stack_cons,stack_nil,cloak_mark,List.append_assoc,
    List.cons_append,List.nil_append,initialWord] using h

end BBZ.Encoding
