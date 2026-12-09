import Definitions.Def_Foundations_FSLoggedHashPort
import Definitions.Def_Foundations_BallotElectionTape

/-! The finite-bit voting oracle on the actual persistent cache tape. The key
encoder is shared across ballot calls. Raw challenge words are retained across
hits, so reducing challenges modulo q commutes with lookup and insertion. -/
namespace Foundations.BallotLedgerTape
open SigabaNeo Cslib ROM BallotElectionHybrid BallotProofGeneration BallotProofCompression
open ElGamalStatementSigma SigabaNeo.Lattices.Algo
abbrev Key (G : Type) := ElGamalStatementSigma.Cipher G × First G
abbrev Ledger (G : Type) := List (Key G × Word)
def table {G : Type} (e : Key G ↪ Word) (s : Ledger G) : Table := s.map fun row => (e row.1,row.2)
def scalar (q : ℕ) (w : Word) : ZMod q := (val w : ℕ)
def typed {G : Type} (q : ℕ) (s : Ledger G) : Log G (ZMod q) := s.map fun row => (row.1,scalar q row.2)
variable {G : Type} [DecidableEq G]
def rawStep (s : Ledger G) (key : Key G) (w : Word) : Word × Ledger G :=
  match s.lookup key with
  | some v => (v,s)
  | none => (w,(key,w)::s)
theorem cache_lookup (e : Key G ↪ Word) (s : Ledger G) (a : Key G) :
    (table e s).lookup (e a)=s.lookup a := by
  induction s with
  | nil => rfl
  | cons row s ih =>
    rcases row with ⟨k,v⟩
    by_cases h : a=k
    · subst k;simp [table,List.lookup]
    · have ne := (e.injective.ne h)
      simpa [table,List.lookup,beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr ne] using ih
theorem typed_lookup (q : ℕ) (s : Ledger G) (a : Key G) :
    (typed q s).lookup a=(s.lookup a).map (scalar q) := by
  induction s with
  | nil => rfl
  | cons row s ih =>
    rcases row with ⟨k,v⟩
    by_cases h : a=k
    · subst k;simp [typed,List.lookup]
    · simpa [typed,List.lookup,beq_eq_false_iff_ne.mpr h] using ih
noncomputable def hashTape (m B t : ℕ) := FSCacheTape.machine m B t
def encode {G : Type} (e : Key G ↪ Word) (r : Word × Ledger G) := encodeTuple [r.1,FSCacheTape.wire (table e r.2)]
theorem tape (e : Key G ↪ Word) (s : Ledger G) (a : Key G) (m B t : ℕ)
    (rows : s.length ≤ m) (ht : t ≤ B) (ha : (e a).length ≤ B) (hs : (FSCacheTape.wire (table e s)).length ≤ B) :
    (hashTape m B t).run (encodeTuple [e a,FSCacheTape.wire (table e s)])=
      (uniformWord t).map (fun w => encode e (rawStep s a w)) ∧
    (hashTape m B t).cost ≤ GGMHM.KM*(400*(m+1)*(FSCacheTape.bound B+1)+3*t)^2 := by
  refine ⟨?_,FSCacheTape.cost ..⟩
  let h : ROM.Params := ⟨B,t⟩
  let u : ROM.State := ⟨table e s,[],[]⟩
  have law := FSCacheTape.hash_law h false m B u (e a) ha (by simpa [u,table]) ht ha hs
  change (FSCacheTape.machine m B h.outLen).run _=_
  rw [law]
  cases hit : s.lookup a with
  | none =>
    rw [hash_fresh _ _ _ _ ha ((cache_lookup e s a).trans hit),PMF.map_comp]
    simp [rawStep,hit,encode,Function.comp_def,program,record,u,table,h]
  | some v =>
    rw [hash_hit _ _ _ _ _ ha ((cache_lookup e s a).trans hit),PMF.pure_map]
    simp only [rawStep,hit,encode]
    exact (PMF.map_const ..).symm

variable {q : ℕ} [Fact q.Prime] [AddCommGroup G] [Module (ZMod q) G] [Fintype G]
theorem ballot_update (t : ℕ) (s : Ledger G) (old : List (ElGamalStatementSigma.Cipher G × Ticket (ZMod q) q))
    (y : ElGamalStatementSigma.Cipher G) (first : First G) (z : ZMod q → ZMod q × ZMod q × ZMod q) :
    (uniformWord t).map (fun w =>
      let a := rawStep s (y,first) w
      let c := scalar q a.1
      ((y,compact c (z c))::old,typed q a.2))=
    (LinearSigma.draw q t).map (BallotElectionBits.install (old,typed q s) y first z) := by
  have draws : (uniformWord t).map (scalar q)=LinearSigma.draw q t := by
    change (BitString.uniformList t).map (((↑) : ℕ → ZMod q) ∘ val)=_
    rw [←PMF.map_comp,DHM.map_val_uniformList,PMF.map_comp];rfl
  rw [←draws,PMF.map_comp]
  apply congrArg (fun f => (uniformWord t).map f)
  funext w
  simp only [Function.comp_apply,BallotElectionBits.install,typed_lookup]
  cases hit : s.lookup (y,first) <;>
    simp [rawStep,hit,BallotElectionBits.install,typed_lookup,post,output,typed,Function.comp_def]

end Foundations.BallotLedgerTape
