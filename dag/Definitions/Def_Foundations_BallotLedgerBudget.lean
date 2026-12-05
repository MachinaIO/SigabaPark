import Definitions.Def_Foundations_BallotLedgerTape

/-! Uniform clock for all ballot-ledger accesses in an election. The association
list can acquire at most one newly framed key/challenge row at each access,
including when a later ballot depends on a previous cache response. -/
namespace Foundations.BallotLedgerBudget
open SigabaNeo Cslib ROM BallotLedgerTape
variable {G : Type} [DecidableEq G]
def growth (K t : ℕ) := 4*(K+t)+11
def cap (K t L m : ℕ) := K+t+L+m*growth K t
def budget (k m B t : ℕ) := GGMHM.KM*(400*(k+m+1)*(FSCacheTape.bound B+1)+3*t)^2
theorem extend (e : Key G ↪ Word) (a : Key G) (s : Ledger G) (w : Word) (K t : ℕ)
    (kw : (e a).length≤K) (wt : w.length≤t) :
    (rawStep s a w).2.length≤s.length+1 ∧
    (FSCacheTape.wire (table e (rawStep s a w).2)).length≤(FSCacheTape.wire (table e s)).length+growth K t := by
  cases hit : s.lookup a with
  | none =>
    simp [rawStep,hit,table,FSCacheTape.wire,FSCacheTape.tagged,GGM.encE,GGM.length_encodeTuple',growth];omega
  | some v => simp [rawStep,hit]
def trace (s : Ledger G) : List (Key G × Word) → Ledger G
  | [] => s
  | (a,w)::rest => trace (rawStep s a w).2 rest
theorem traceBound (e : Key G ↪ Word) (K t : ℕ) (s : Ledger G) (xs : List (Key G × Word))
    (width : ∀ row∈xs,(e row.1).length≤K ∧ row.2.length≤t) :
    (trace s xs).length≤s.length+xs.length ∧ (FSCacheTape.wire (table e (trace s xs))).length≤
      (FSCacheTape.wire (table e s)).length+xs.length*growth K t := by
  induction xs generalizing s with
  | nil => simp [trace]
  | cons row xs ih =>
    obtain ⟨a,w⟩ := row
    obtain ⟨ha,hw⟩ := width _ (List.Mem.head _)
    obtain ⟨ct,sz⟩ := extend e a s w K t ha hw
    obtain ⟨ct',sz'⟩ := ih (rawStep s a w).2 (fun v hv => width v (List.Mem.tail _ hv))
    simp only [trace,List.length_cons,Nat.add_mul,Nat.one_mul]
    constructor <;> omega

theorem uniform (e : Key G ↪ Word) (K t m : ℕ) (s : Ledger G) (xs : List (Key G × Word))
    (num : xs.length≤m) (width : ∀ row∈xs,(e row.1).length≤K ∧ row.2.length≤t)
    (a : Key G) (ha : (e a).length≤K) :
    let L := (FSCacheTape.wire (table e s)).length
    let B := cap K t L m
    let M := hashTape (s.length+m) B t
    let u := trace s xs
    M.run (encodeTuple [e a,FSCacheTape.wire (table e u)])=(uniformWord t).map (fun w => encode e (rawStep u a w)) ∧
      m*M.cost≤m*budget s.length m B t := by
  intro L B M u
  obtain ⟨rows,bytes⟩ := traceBound e K t s xs width
  have hz := Nat.mul_le_mul_right (growth K t) num
  obtain ⟨law,price⟩ := tape e u a (s.length+m) B t (by dsimp [u];omega) (by unfold B cap;omega)
    (by unfold B cap;omega) (by dsimp [B,L,cap,u];omega)
  exact ⟨law,Nat.mul_le_mul_left _ price⟩
end Foundations.BallotLedgerBudget
