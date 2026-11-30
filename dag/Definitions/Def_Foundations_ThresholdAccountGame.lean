import Definitions.Def_Foundations_ThresholdAccountCorrect
import Definitions.Def_Foundations_ThresholdSigKeyAverage

/-! Game 22.3 with all keys except the designated victim disclosed. Its actual
adaptive signing transcript yields a fresh ordinary forgery for the fixed victim,
without a union bound over parties. -/
namespace Foundations.ThresholdAccountGame
open SigabaNeo Threshold GenericThresholdSig ThresholdSigVariants Cslib.Probability.PMF
open GenericThresholdSig.SecurityTrace (extract)
abbrev W := List Bool
abbrev Keys := W × W × W

noncomputable def ask (p : ThresholdSig.Params) (I : Impl ThresholdSig.sig) (j : ℕ) (k : Keys)
    (q : Fin 1 × W) (used : Finset W) :=
  if ThresholdSig.IsMsg p q.2 then
    (ThresholdSig.sign p I (share p.n k.2.2 j) q.2).map fun z => (z,insert q.2 used)
  else PMF.pure ([],used)

noncomputable def input (p : ThresholdSig.Params) (j : ℕ) (k : Keys) :=
  encodeTuple [ThresholdSig.paramsWord p,unary j,k.1,k.2.1,
    encodeTuple (sharesAt p.n k.2.2 ((Finset.Icc 1 p.n).erase j))]

def fresh (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (j : ℕ) (pk : W) (r : W × Finset W) :=
  ∃ m w v, decodeArgs 2 r.1=some [m,w] ∧ ThresholdSig.IsMsg p m ∧ m∉r.2 ∧
    extract p.n p.t (Signature.cost S) j w=some v ∧ ok b S (share p.n pk j) m v

open Classical in
noncomputable def extracted (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (j : ℕ) (A : Machine 1) :=
  (ThresholdSig.keyGen p I).bind fun k => (A.runWith (ask p I j k) (input p j k) ∅).map fun r =>
    decide (fresh p b S j k.1 r)

theorem bounded (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (law : Laws p b S I (Signature.cost S)) (j : ℕ) (A : Machine 1) :
    (frameGame (ThresholdAccountTrace.machine (VerifyTape.maxInput p b S)) p I j A) true ≤
      extracted p b S I j A true := by
  classical
  unfold frameGame extracted
  apply bind_apply_mono_on_support
  intro k hk
  change ((A.runWith (ask p I j k) (input p j k) ∅).bind _) true ≤ _
  rw [← PMF.bind_pure_comp]
  apply bind_apply_mono_on_support
  rintro ⟨o,used⟩ _
  by_cases h : fresh p b S j k.1 (o,used)
  · simp [h,PMF.coe_le_one]
  · simp only [Function.comp_apply,h,decide_false,PMF.pure_apply,ite_false,reduceCtorEq] 
    apply le_of_eq
    apply (PMF.apply_eq_zero_iff ..).mpr
    intro win
    split at win
    · next m z he =>
      split at win
      · next okmsg =>
        obtain ⟨acc,ha,win⟩ := (PMF.mem_support_bind_iff ..).mp win
        rw [law.verify k hk m z okmsg.1] at ha
        obtain rfl := (PMF.mem_support_pure_iff ..).mp ha
        obtain ⟨idx,ht,hy⟩ := (PMF.mem_support_bind_iff ..).mp win
        obtain hy := (PMF.mem_support_pure_iff ..).mp hy
        by_cases vld : valid b S p.n p.t (Signature.cost S) k.1 m z
        · cases idx with
          | none => simp at hy
          | some J =>
            have hj : j∈J := by simpa [vld] using hy.symm
            obtain ⟨K,ws,hK,len,width,ze,clean⟩ := vld
            have mem := hk
            rw [law.gen] at mem
            obtain ⟨ks,hks,eq⟩ := (PMF.mem_support_map_iff ..).mp mem
            have good := iid_support _ _ _ hks
            have size := CombineTape.input_len p b S ks m K ws good.1 good.2 okmsg.1 hK len width
            simp [GGM.length_encodeTuple'] at size
            have bounds : k.1.length≤VerifyTape.maxInput p b S ∧ m.length≤VerifyTape.maxInput p b S ∧
                z.length≤VerifyTape.maxInput p b S := by
              rw [← eq,ze]; simp [VerifyTape.maxInput,signature,GGM.length_encodeTuple'];omega
            obtain ⟨v,hv,acc⟩ := ThresholdAccountTrace.victim p b S _ _ j k.1 m z bounds.1 bounds.2.1 bounds.2.2
              ⟨K,ws,hK,len,width,ze,clean⟩ J ht hj
            exact h ⟨m,z,v,he,okmsg.1,okmsg.2,hv,acc⟩
        · simp [vld] at hy
      · simpa using win
    · simpa using win

end Foundations.ThresholdAccountGame
