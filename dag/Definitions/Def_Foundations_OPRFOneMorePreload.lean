import Definitions.Def_Foundations_OPRFOneMoreTerminalTape

/-! # Allocating all one-more challenges before receiver execution
The emulator consumes a ticket only at a fresh first-cache entry. Repeated and
malformed requests cannot shift the ordinals of later proposals. Unused tickets
form a suffix of the challenger's ledger and never contribute a scored answer. -/
namespace Foundations.OPRFOneMorePreload
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView
open Cslib.Probability.PMF
variable {G Y X α β : Type} [DecidableEq G] [DecidableEq X]

inductive Capacity : Target G Y α → ℕ → Prop
  | done (a n) : Capacity (.done a) n
  | coin {k n} (h : ∀ v,Capacity (k v) n) : Capacity (.coin k) n
  | localDraw {k n} (h : ∀ v,Capacity (k v) n) : Capacity (.localDraw k) n
  | challenge {k n} (h : ∀ v,Capacity (k v) n) : Capacity (.challenge k) (n+1)
  | solve {a k n} (h : ∀ v,Capacity (k v) n) : Capacity (.solve a k) n

theorem more {P : Target G Y α} {n : ℕ} (h : Capacity P n) : Capacity P (n+1) := by
  induction h with
  | done => exact .done _ _
  | coin _ ih => exact .coin ih
  | localDraw _ ih => exact .localDraw ih
  | challenge _ ih => exact .challenge ih
  | solve _ ih => exact .solve ih

theorem compiled (P : Receiver X G Y) (n : ℕ) (h : Budget P n) (s : Cache X G Y) :
    Capacity (compile P s) n := by
  induction h generalizing s with
  | done => exact .done _ _
  | coin _ ih => exact .coin (fun v => ih v s)
  | sender _ ih => exact more (.solve (fun v => ih v s))
  | first _ ih =>
    unfold compile withFirst;split
    · exact more (ih _ _)
    · exact .challenge (fun v => ih v _)
  | @second x w k n h ih =>
    have localCap (st : Cache X G Y) : Capacity (withSecond st x w (fun y t => compile (k y) t)) n := by
      unfold withSecond;split
      · exact ih _ _
      · exact .localDraw (fun v => ih v _)
    unfold compile withFirst;split
    · exact more (localCap _)
    · exact .challenge (fun v => localCap _)

def drain (fallback : G) : Target G Y α → List G → Target G Y α
  | .done a,_ => .done a
  | .coin k,l => .coin (fun b => drain fallback (k b) l)
  | .localDraw k,l => .localDraw (fun v => drain fallback (k v) l)
  | .solve a k,l => .solve a (fun v => drain fallback (k v) l)
  | .challenge k,[] => drain fallback (k fallback) []
  | .challenge k,v::l => drain fallback (k v) l

noncomputable def bank (U : PMF G) : ℕ → PMF (List G)
  | 0 => PMF.pure []
  | n+1 => U.bind fun v => (bank U n).map (v::·)

def preload : ℕ → (List G → Target G Y α) → Target G Y α
  | 0,k => k []
  | n+1,k => .challenge (fun v => preload n (fun l => k (v::l)))

def pad (l : Ledger G) (xs : List G) : Ledger G := {l with challenges:=l.challenges++xs}

theorem prefetched (U : PMF G) (V : PMF Y) (power : G → G) (n : ℕ)
    (k : List G → Target G Y α) (l : Ledger G) :
    target U V power (preload n k) l = (bank U n).bind fun xs => target U V power (k xs) (pad l xs) := by
  induction n generalizing l k with
  | zero => simp [preload,bank,pad]
  | succ n ih => simp [preload,target,bank,PMF.bind_bind,PMF.bind_map,ih,pad,Function.comp_def]

def Stable (see : α × Ledger G → β) (d : PMF (α × Ledger G)) :=
  ∀ z∈d.support,∀ xs,see (z.1,pad z.2 xs)=see z

private theorem child {Z : Type} (see : α × Ledger G → β) (d : PMF Z) (k : Z → PMF (α × Ledger G))
    (h : Stable see (d.bind k)) (z : Z) (hz : z∈d.support) : Stable see (k z) :=
  fun r hr => h r ((PMF.mem_support_bind_iff ..).mpr ⟨z,hz,hr⟩)

theorem delayed (U : PMF G) (V : PMF Y) (power : G → G) (fallback : G) (see : α × Ledger G → β)
    (P : Target G Y α) (n : ℕ) (budget : Capacity P n) (l : Ledger G)
    (h : Stable see (target U V power P l)) :
    ((bank U n).bind (fun xs => (target U V power (drain fallback P xs) (pad l xs)).map see)) =
      (target U V power P l).map see := by
  induction budget generalizing l with
  | done a n =>
    simp only [drain,target,PMF.pure_map]
    trans (bank U n).bind fun _ => PMF.pure (see (a,l))
    · apply congrArg (PMF.bind _);funext xs;rw [h (a,l) (by simp [target]) xs]
    · exact PMF.bind_const ..
  | @coin k n _ ih =>
    simp only [drain,target,PMF.map_bind]
    rw [PMF.bind_comm]
    apply Probability.PMF.bind_congr_on_support
    intro b hb
    exact ih b l (child _ _ _ h b hb)
  | @localDraw k n _ ih =>
    simp only [drain,target,PMF.map_bind]
    rw [PMF.bind_comm]
    apply Probability.PMF.bind_congr_on_support
    intro y hy
    exact ih y l (child _ _ _ h y hy)
  | @solve a k n _ ih => exact ih (power a) _ h
  | @challenge k n _ ih =>
    simp only [bank,PMF.bind_bind,PMF.bind_map,drain,target,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro v hv
    simpa [pad,Function.comp_def,drain] using ih v {l with challenges:=l.challenges++[v]} (child _ _ _ h v hv)

theorem score (U : PMF G) (V : PMF Y) (power : G → G) (fallback : G)
    (C : Codec G Y) (A : Machine 3) (x : Word) :
    let P := compile (replay C A A.time (A.machine.initialConfig x)) {}
    (target U V power (preload A.time (fun xs => drain fallback P xs)) {}).map (targetWin power) =
      (A.runWith (host C U V power) x ({},0)).map (fun r => sourceWin power r.2) := by
  classical
  intro P
  obtain ⟨e,hlegal⟩ := tape_reduction C A U V power x
  rw [prefetched,PMF.map_bind,delayed U V power fallback _ P A.time (compiled _ _ (clock ..) {})]
  · exact e
  · intro z hz xs
    have valid := (hlegal z hz).1
    have eq : z.1.filter (rightDH power (pad z.2 xs))=z.1.filter (rightDH power z.2) := by
      apply Finset.filter_congr
      intro a ha
      simp only [rightDH,pad,List.getElem?_append_left (valid a ha)]
    simp only [targetWin]
    rw [eq]
    rfl

end Foundations.OPRFOneMorePreload
