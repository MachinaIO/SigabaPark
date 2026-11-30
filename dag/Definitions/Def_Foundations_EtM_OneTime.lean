import Definitions.Def_Foundations_EtM_RedCost
import Definitions.Def_Foundations_EtM_Machines

/-! # Single-use encrypt-then-MAC
A forgery run exceeding its quota of successful queries loses. Each signing
query in the reduction corresponds to one issued ciphertext. The confidentiality
game quantifies over single-challenge machines and uses the cipher's semantic
security experiment with its one-use oracle.
-/
namespace Foundations.EtM.OneTime
open SigabaNeo Cslib
open scoped ENNReal
variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
  (mac : Impl MAC.sig)

noncomputable def forge (p : MAC.Params) (I : Impl MAC.sig) (A : Machine 1) : PMF Bool :=
  (uniformWord p.keyLen).bind fun k =>
    (A.runWith (MAC.signOracle p I k) (MAC.paramsWord p) []).bind fun r =>
      if r.2.length ≤ 1 then MAC.forgeryWins p I k r.2 r.1 else PMF.pure false

noncomputable def integrity (p : Cipher.Params) (I : Impl AE.sig) (A : Machine 1) : PMF Bool :=
  (uniformWord p.keyLen).bind fun k =>
    (A.runWith (AE.ciOracle p I k) (Cipher.paramsWord p) []).bind fun r =>
      if r.2.length ≤ 1 then
        if r.1 ∈ r.2 then PMF.pure false else (AE.dec p I k r.1).map fun d => decide (AE.AcceptsMsg p d)
      else PMF.pure false

variable {secBits pE pM e mac} {I : Impl AE.sig}
theorem integrity_le (h : IsEtMImpl secBits pE pM e mac I) (hct : CtIsMsg pE pM e) (A B : Machine 1)
    (hB : CIReductionLaw secBits pE pM e mac A B) :
    integrity (params secBits pE pM) I A true ≤ forge pM mac B true := by
  unfold integrity forge
  show ((BitString.uniformList (pE.keyLen + pM.keyLen)).bind _) true ≤ _
  rw [BitString.uniformList_add, PMF.bind_bind]
  simp only [PMF.bind_map]
  rw [PMF.bind_comm]
  refine bind_apply_le _ _ _ _ fun km hkm => ?_
  have hkm' := BitString.length_of_mem_support_uniformList hkm
  rw [hB km hkm', PMF.bind_bind]
  refine bind_apply_le _ _ _ _ fun ke hke => ?_
  have hke' := BitString.length_of_mem_support_uniformList hke
  show (A.runWith (AE.ciOracle (params secBits pE pM) I (ke ++ km))
      (Cipher.paramsWord (params secBits pE pM)) []).bind _ true ≤ _
  rw [ciRun_eq h hct ke km hke' hkm' A, PMF.bind_map]
  refine bind_apply_le _ _ _ _ fun r _ => ?_
  change (if (ctsOf r.2).length ≤ 1 then _ else PMF.pure false) true ≤
    (if r.2.length ≤ 1 then _ else PMF.pure false) true
  rw [show (ctsOf r.2).length = r.2.length by simp [ctsOf]]
  by_cases quota : r.2.length ≤ 1
  · simp only [if_pos quota]
    refine le_trans ?_ (ciWin_le h ke km hke' hkm' r.2 r.1)
    split_ifs
    · exact le_rfl
    · exact map_acceptsMsg_le _ _
  · simp [quota]

/-- A one-query strategy can retain arbitrary private state between choosing
its challenge pair and processing the reply. A strategy that skips its query
is included by ignoring the answer. -/
def OneQuery (A : Machine 1) (input : List Bool) : Prop :=
  ∃ (request : PMF (List Bool × List Bool)) (finish : List Bool → List Bool → PMF (List Bool)),
    ∀ (S : Type) (O : Fin 1 × List Bool → StateT S PMF (List Bool)) (s : S),
      (A.runWith O input s).map Prod.fst =
        request.bind fun r => ((O (0,r.1) s).map Prod.fst).bind (finish r.2)

theorem one_congr {A : Machine 1} {input : List Bool} (h : OneQuery A input)
    {S T : Type} (O : Fin 1 × List Bool → StateT S PMF (List Bool))
    (U : Fin 1 × List Bool → StateT T PMF (List Bool)) (s : S) (t : T)
    (hOU : ∀ q, (O q s).map Prod.fst = (U q t).map Prod.fst) :
    (A.runWith O input s).map Prod.fst = (A.runWith U input t).map Prod.fst := by
  obtain ⟨request,finish,law⟩ := h
  rw [law,law]
  simp_rw [hOU]

end Foundations.EtM.OneTime
