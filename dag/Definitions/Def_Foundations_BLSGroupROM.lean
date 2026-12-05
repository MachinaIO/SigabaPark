import Definitions.Def_Foundations_ROM
import Definitions.Def_Foundations_Pairing_Certified

/-!
# Exact hash-to-G1 and the masked challenge in BLS

Boneh–Shoup §15.5.1 and Exercise 15.5. Fresh coordinates are uniform
G1 elements. The encoded answer goes on the public port and its scalar
stays private. A simulator memoizes a mark and a uniform scalar r,
answering with [r]G1 or [r+β]G1. The joint law of every adaptive
machine's output and the visible table is unchanged for each fixed β,
including repeated queries. This is the hash simulation in the proof
of Theorem 15.1, before aborting on a marked signing query.
-/
namespace Foundations.BLSGroupROM
open SigabaNeo Cslib Pairing ROM

variable (P : Certified.Params)

instance : NeZero P.val.q := ⟨(Pairing.Params.primes_of_check P.property.1).2.ne_zero⟩

abbrev Scalar (P : Certified.Params) := Fin P.val.q
abbrev Entry (P : Certified.Params) := Bool × Scalar P
abbrev Cache (P : Certified.Params) := List (Word × Entry P)

noncomputable def uniformScalar := Probability.PMF.uniformOfFintype (Scalar P)

noncomputable def groupLaw := (uniformScalar P).map (fun r => P.val.g1 r.val)

def exponent (β : Scalar P) (e : Entry P) : Scalar P :=
  if e.1 then e.2 + β else e.2

def reveal (β : Scalar P) (e : Entry P) : Word := P.val.g1 (exponent P β e).val

noncomputable def privateLaw (mark : PMF Bool) : PMF (Entry P) :=
  mark.bind fun b => (uniformScalar P).map (fun r => (b,r))

theorem fresh_masked (β : Scalar P) (mark : PMF Bool) :
    (privateLaw P mark).map (reveal P β) = groupLaw P := by
  have shifted := Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight β)
  have each (b : Bool) : ((uniformScalar P).map fun r => reveal P β (b,r)) = groupLaw P := by
    cases b
    · rfl
    · unfold groupLaw
      conv_rhs => rw [show uniformScalar P = _ from shifted.symm, PMF.map_comp]
      rfl
  simp only [privateLaw, PMF.map_bind, PMF.map_comp]
  change (mark.bind fun b => (uniformScalar P).map (fun r => reveal P β (b,r))) = _
  simp_rw [each]
  simp

def publicTable (β : Scalar P) (c : Cache P) : Table :=
  c.map fun (x,e) => (x,reveal P β e)

/-- Keep the same bounded input policy as ROM.hash. -/
noncomputable def publicHash (maxInput : ℕ) (x : Word) : StateT Table PMF Word :=
  if x.length ≤ maxInput then memoize (fun _ => groupLaw P) x else pure []

noncomputable def privateHash (β : Scalar P) (mark : PMF Bool) (maxInput : ℕ)
    (x : Word) : StateT (Cache P) PMF Word := fun c =>
  if x.length ≤ maxInput then (memoize (fun _ => privateLaw P mark) x c).map
    (fun (e,c') => (reveal P β e,c')) else PMF.pure ([],c)

theorem project_query (β : Scalar P) (mark : PMF Bool) (L : ℕ) (x : Word) (c : Cache P) :
    (privateHash P β mark L x c).map (fun (w,c') => (w,publicTable P β c')) =
      publicHash P L x (publicTable P β c) := by
  by_cases hx : x.length ≤ L
  · simp only [privateHash,publicHash,hx,ite_true,PMF.map_comp]
    exact memoize_map (Function.Embedding.refl Word) (reveal P β)
      (fun _ => privateLaw P mark) (fun _ => groupLaw P)
      (fun _ => (fresh_masked P β mark).symm) x c
  · simp [privateHash,publicHash,hx]; rfl

theorem adaptive_hash (β : Scalar P) (mark : PMF Bool) (L : ℕ)
    (A : Machine 1) (input : Word) :
    (A.runWith (fun q => privateHash P β mark L q.2) input []).map
      (fun (w,c) => (w,publicTable P β c)) =
    A.runWith (fun q => publicHash P L q.2) input [] :=
  ProbOracleComp.runWith_map_state (fun q : Fin 1 × Word => privateHash P β mark L q.2)
    (fun q => publicHash P L q.2) (publicTable P β)
    (fun q => project_query P β mark L q.2) (A.machine.runOracle A.time input) []

/-- The scalar exponents in the eager forgery game can stay hidden throughout
an adaptive computation. Only encoded group elements are returned. -/
theorem lazy_eq_eager {I T : Type} [Fintype I] [DecidableEq I]
    (code : I ↪ Word) (L : ℕ) (valid : ∀ i, (code i).length ≤ L)
    (C : ProbOracleComp (fun _ : I => Word) T) :
    (ProbOracleComp.runWith (fun i => publicHash P L (code i)) C []).map Prod.fst =
      (Probability.PMF.pi (fun _ : I => uniformScalar P)).bind
        (fun f => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun i => PMF.pure (P.val.g1 (f i).val))) C) := by
  simp only [publicHash,valid,ite_true]
  exact (RandomOracle.interpret_prob_eq_memoize_map code (fun r : Scalar P => P.val.g1 r.val)
    (fun _ => uniformScalar P) (fun _ => groupLaw P) (fun _ => rfl) C).symm

end Foundations.BLSGroupROM
