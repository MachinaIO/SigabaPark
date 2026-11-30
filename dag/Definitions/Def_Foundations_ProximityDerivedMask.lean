import Definitions.Def_Foundations_ProximityMaskBias
import Definitions.Def_Foundations_ModuloChallenge
import Definitions.Def_Foundations_PRFOutputBlocksSingle

namespace Foundations.ProximityComparison.Derived
open Cslib SigabaNeo PRFOutputBlocks Probability.PMF

/-- A label selects one pair of field masks from a shared PRF seed. -/
def label {n : ℕ} (x : Fin n → Bool) : Fin 1 ↪ (Fin n → Bool) :=
  ⟨fun _ => x, fun _ _ _ => Subsingleton.elim ..⟩

noncomputable def machine (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (P : ℕ) :=
  let q := params s p 1
  (Generator.evaluator I).andThenLin ((Single.before q).andThenLin (ModuloChallenge.converter q (P*P)))

noncomputable def bound (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) :=
  let q := params s p 1
  500000*(Generator.evaluator I).cost*(500000*Single.beforeCost q*ModuloChallenge.bound q)

theorem cost (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (P : ℕ) :
    (machine s p I P).cost ≤ bound s p I := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul_left
  exact (Machine.cost_andThenLin_le_mul ..).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Single.before_cost _)) (ModuloChallenge.cost_converter ..))

theorem run (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (P : ℕ) [Fact P.Prime]
    (x : Fin p.inLen → Bool) (k : List Bool) (hk : k.length = p.keyLen)
    (hf : PRF.WellFormed p I) (hP : P*P ≤ 2^(params s p 1).outLen) :
    (machine s p I P).run (RevocationTree.SenderPrep.arg (PRF.paramsWord p) k (PRF.funWord x)) =
      (PRF.eval p I k (PRF.funWord x)).map (ModuloChallenge.reduce (params s p 1) (P*P)) := by
  rw [machine,Machine.run_andThenLin,Generator.evaluator_run,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  have hl : y.length = (params s p 1).outLen := by
    simpa [params] using hf k _ hk (PRF.funWord_length x) y hy
  rw [Machine.run_andThenLin,Single.before_run _ _ hl.le,PMF.pure_bind,ModuloChallenge.run_converter _ _ hP _ hl]
  rfl

theorem words (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (x : Fin p.inLen → Bool) :
    ModuloChallenge.words (params s p 1) (Generator.impl s p I 1 (label x)) =
      (uniformWord p.keyLen).bind (fun k => PRF.eval p I k (PRF.funWord x)) := by
  unfold ModuloChallenge.words
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  rw [Generator.run_generator _ _ _ _ _ _ (BitString.length_of_mem_support_uniformList hk)]
  simp [points,List.ofFn_succ,collect,PRF.evalOracle,PRF.funWord_length,label,PMF.map_comp,Function.comp_def]
  exact PMF.map_id _

theorem security (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (P : ℕ) [Fact P.Prime]
    (x : Fin p.inLen → Bool) (hf : PRF.WellFormed p I) (hs : PRF.Secure p I)
    (hbits : 2^s*Single.factor s p ≤ 2^p.secBits) (hP : P*P ≤ 2^(params s p 1).outLen)
    (A : Machine) :
    let q := params s p 1
    |A.acceptProb ((uniformWord p.keyLen).bind fun k => (machine s p I P).run
        (RevocationTree.SenderPrep.arg (PRF.paramsWord p) k (PRF.funWord x))) -
      A.acceptProb ((uniformOfFintype (ZMod P × ZMod P)).map
        (fun z => ModuloChallenge.residue q ((Mask.pair P).symm z)))| ≤
      Real.sqrt ((500000*(ModuloChallenge.bound q : ℝ)*A.cost)/2^s) + Mask.error P q.outLen := by
  let q := params s p 1
  have h := ModuloChallenge.secure_interval q (Generator.impl s p I 1 (label x)) (P*P) hP
    (Generator.wellFormed _ _ _ _ _ hf) (Single.secure _ _ _ _ hf hs hbits) A
  rw [words,PMF.map_bind] at h
  dsimp only
  rw [← uniformOfFintype_map_equiv (Mask.pair P),PMF.map_comp]
  simp only [Function.comp_def,Equiv.symm_apply_apply] 
  have hr := Probability.PMF.bind_congr_on_support (uniformWord p.keyLen) _ _
    (fun k hk => run s p I P x k (BitString.length_of_mem_support_uniformList hk) hf hP)
  rw [hr]
  exact h

end Foundations.ProximityComparison.Derived
