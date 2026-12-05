import Definitions.Def_Foundations_OPRFDHTranscript
import Mathlib.Data.List.NodupEquivFin
/-! # Adaptive OPRF receiver simulation by challenge and solve calls
The receiver can interleave first-hash, second-hash and sender queries with private coins.
The wrapper issues one challenge on first use of an input at either hash port and one solve
for each sender call. It memoizes the second hash locally. Group exponentiation occurs only
in the host for solve requests. Challenge numbering starts at zero internally. -/
namespace Foundations.OPRFOneMoreClient
open Cslib Cslib.Probability.PMF
variable {X G Y : Type} [DecidableEq X] [DecidableEq G]

inductive Receiver (X G Y : Type) where
  | done
  | coin (next : Bool → Receiver X G Y)
  | first (x : X) (next : G → Receiver X G Y)
  | second (x : X) (w : G) (next : Y → Receiver X G Y)
  | sender (v : G) (next : G → Receiver X G Y)

/-- Target programs can request fresh challenges and solve group words. Their other
random draws are the local simulation of the second hash and the receiver's private coins. -/
inductive Target (G Y α : Type) where
  | done (a : α)
  | coin (next : Bool → Target G Y α)
  | localDraw (next : Y → Target G Y α)
  | challenge (next : G → Target G Y α)
  | solve (v : G) (next : G → Target G Y α)

structure Cache (X G Y : Type) where
  first : List (X × G) := []
  second : List ((X × G) × Y) := []

def inputs (s : Cache X G Y) := s.first.map Prod.fst
def pairs (s : Cache X G Y) : Finset (ℕ × G) :=
  (s.second.map (fun z => ((inputs s).idxOf z.1.1,z.1.2))).toFinset

def putFirst (s : Cache X G Y) (x : X) (v : G) :=
  {s with first := s.first++[(x,v)]}
def putSecond (s : Cache X G Y) (x : X) (w : G) (y : Y) :=
  {s with second := ((x,w),y)::s.second}

def withFirst {α : Type} (s : Cache X G Y) (x : X) (next : G → Cache X G Y → Target G Y α) :=
  match s.first.lookup x with
  | some v => next v s
  | none => Target.challenge (fun v => next v (putFirst s x v))

def withSecond {α : Type} (s : Cache X G Y) (x : X) (w : G)
    (next : Y → Cache X G Y → Target G Y α) :=
  match s.second.lookup (x,w) with
  | some y => next y s
  | none => Target.localDraw (fun y => next y (putSecond s x w y))

def compile (P : Receiver X G Y) (s : Cache X G Y) : Target G Y (Finset (ℕ × G)) :=
  match P with
  | .done => .done (pairs s)
  | .coin k => .coin (fun b => compile (k b) s)
  | .first x k => withFirst s x (fun v st => compile (k v) st)
  | .second x w k => withFirst s x (fun _ st => withSecond st x w (fun y t => compile (k y) t))
  | .sender v k => .solve v (fun w => compile (k w) s)

structure Ledger (G : Type) where
  challenges : List G := []
  solves : ℕ := 0

noncomputable def target {α : Type} (U : PMF G) (V : PMF Y) (power : G → G)
    (P : Target G Y α) (l : Ledger G) : PMF (α × Ledger G) :=
  match P with
  | .done a => PMF.pure (a,l)
  | .coin k => (uniformOfFintype Bool).bind fun b => target U V power (k b) l
  | .localDraw k => V.bind fun y => target U V power (k y) l
  | .challenge k => U.bind fun v => target U V power (k v) {l with challenges := l.challenges++[v]}
  | .solve v k => target U V power (k (power v)) {l with solves := l.solves+1}

noncomputable def firstLaw (U : PMF G) (s : Cache X G Y) (x : X) : PMF (G × Cache X G Y) :=
  match s.first.lookup x with
  | some v => PMF.pure (v,s)
  | none => U.map fun v => (v,putFirst s x v)

noncomputable def secondLaw (V : PMF Y) (s : Cache X G Y) (x : X) (w : G) : PMF (Y × Cache X G Y) :=
  match s.second.lookup (x,w) with
  | some y => PMF.pure (y,s)
  | none => V.map fun y => (y,putSecond s x w y)

/-- Instrumented lazy ROM execution. First-use allocation at the second port keeps
unobserved first-hash values available for scoring, even without an explicit first-hash request. -/
noncomputable def source (U : PMF G) (V : PMF Y) (power : G → G)
    (P : Receiver X G Y) (s : Cache X G Y) (n : ℕ) : PMF (Cache X G Y × ℕ) :=
  match P with
  | .done => PMF.pure (s,n)
  | .coin k => (uniformOfFintype Bool).bind fun b => source U V power (k b) s n
  | .first x k => (firstLaw U s x).bind fun z => source U V power (k z.1) z.2 n
  | .second x w k => (firstLaw U s x).bind fun z => (secondLaw V z.2 x w).bind fun t =>
      source U V power (k t.1) t.2 n
  | .sender v k => source U V power (k (power v)) s (n+1)

def view (z : Cache X G Y × ℕ) : Finset (ℕ × G) × Ledger G :=
  (pairs z.1,⟨z.1.first.map Prod.snd,z.2⟩)

/-- Equality of the complete target output and the scored source transcript for every
adaptive receiver, including repetitions and second-hash requests before first-hash requests. -/
theorem exact_law (U : PMF G) (V : PMF Y) (power : G → G)
    (P : Receiver X G Y) (s : Cache X G Y) (n : ℕ) :
    target U V power (compile P s) ⟨s.first.map Prod.snd,n⟩ =
      (source U V power P s n).map view := by
  induction P generalizing s n with
  | done => simp [compile,target,source,view]
  | coin k ih => simp only [compile,target,source,PMF.map_bind]; exact congrArg _ (funext fun b => ih b s n)
  | sender v k ih => exact ih (power v) s (n+1)
  | first x k ih =>
    unfold compile withFirst source firstLaw
    cases h : s.first.lookup x with
    | some v => simpa [PMF.pure_bind] using ih v s n
    | none =>
      simp only [target,PMF.bind_map,PMF.map_bind,Function.comp_apply]
      apply congrArg (PMF.bind U); funext v
      simpa [putFirst] using ih v (putFirst s x v) n
  | second x w k ih =>
    have second (t : Cache X G Y) :
        target U V power (withSecond t x w (fun y st => compile (k y) st)) ⟨t.first.map Prod.snd,n⟩ =
        ((secondLaw V t x w).bind fun z => source U V power (k z.1) z.2 n).map view := by
      unfold withSecond secondLaw
      cases h : t.second.lookup (x,w) with
      | some y => simpa [PMF.pure_bind] using ih y t n
      | none =>
        simp only [target,PMF.bind_map,PMF.map_bind,Function.comp_apply]
        exact congrArg _ (funext fun y => ih y (putSecond t x w y) n)
    unfold compile withFirst source firstLaw
    cases h : s.first.lookup x with
    | some v => simpa using second s
    | none =>
      simp only [target,PMF.bind_map,PMF.map_bind,Function.comp_apply]
      apply congrArg (PMF.bind U); funext v
      simpa [putFirst,PMF.map_bind] using second (putFirst s x v)

end Foundations.OPRFOneMoreClient
