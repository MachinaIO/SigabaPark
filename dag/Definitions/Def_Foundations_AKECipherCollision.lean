import Definitions.Def_Foundations_AKEClockDomains
import Definitions.Def_Foundations_PKEPublicEmbedding
import Definitions.Def_Foundations_HashExtensionCost

/-! # AKE1 ciphertext repetitions under an honest encryption key
For a supported plaintext with a distinct equal-length alternative, the
collision probability of two independent encryptions is exactly the advantage
of a native two-query CCA distinguisher. The bound charges its actual clock
and description. Neither encryption determinism nor a separate ciphertext
unpredictability assumption is required.
-/
namespace Foundations.AKECipherCollision
open SigabaNeo Cslib AKEPartner

noncomputable def pairs (p : PKE.Params) (I : Impl PKE.sig) (x y : W) :=
  (PKE.keyGen p I).bind fun keys =>
    (PKE.enc p I keys.1 x).bind fun c => (PKE.enc p I keys.1 y).map fun d => (c,d)

noncomputable def test (I : Impl PKE.sig) (x y : W) := PKE.PublicEmbedding.extend
  (HashExtensionProbe.machine (encodeTuple [x,y]) (encodeTuple [x,x]) (I.machine PKE.Alg.enc).time)

theorem experiment (p : PKE.Params) (I : Impl PKE.sig) (x y : W)
    (hx : PKE.IsMsg p x) (hy : PKE.IsMsg p y) (len : x.length=y.length) (b : Bool) :
    PKE.ccaExp p I false b (test I x y)=(pairs p I (if b then y else x) x).map
      (fun z => ([decide (z.1=z.2)],[z.1,z.2])) := by
  have parse (a c : W) : decodeArgs 2 (encodeTuple [a,c])=some [a,c] := CPACipher.decodeArgs_encodeTuple [a,c]
  unfold PKE.ccaExp pairs test
  rw [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro keys _
  rw [PKE.PublicEmbedding.extend_run,HashExtensionProbe.driver_law]
  simp only [PKE.ccaOracle,show (0:Fin 1).castSucc=PKE.encOp from rfl,ite_true,Bool.false_eq_true,false_and,
    ite_false,PKE.encAnswer,parse,hx,hy,len,and_self,ite_self,PMF.bind_map,PMF.map_bind,PMF.map_comp,
    Function.comp_def,List.nil_append,List.cons_append]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  apply Probability.PMF.map_congr_on_support
  intro d hd
  have w₁ := ElGamalR.length_out1_le I PKE.Alg.enc _ _ c hc
  have w₂ := ElGamalR.length_out1_le I PKE.Alg.enc _ _ d hd
  simp [List.take_of_length_le w₁,List.take_of_length_le w₂]

theorem off_diagonal (p : PKE.Params) (I : Impl PKE.sig) (x y : W)
    (correct : PKE.Correct p I) (hx : PKE.IsMsg p x) (hy : PKE.IsMsg p y) (diff : x≠y) :
    prob (pairs p I y x) (fun z => z.1=z.2)=0 := by
  unfold prob
  have zero : (pairs p I y x).toOuterMeasure {z | z.1=z.2}=0 := by
    apply (PMF.toOuterMeasure_apply_eq_zero_iff ..).mpr
    apply Set.disjoint_left.mpr
    intro z hz eq
    obtain ⟨keys,hk,h⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨c,hc,h⟩ := (PMF.mem_support_bind_iff ..).mp h
    obtain ⟨d,hd,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    change c=d at eq
    subst d
    exact PKE.PublicComparison.separate p I correct hk hx hy diff hd hc
  rw [zero,ENNReal.toReal_zero]

theorem bit (p : PKE.Params) (I : Impl PKE.sig) (x y : W)
    (hx : PKE.IsMsg p x) (hy : PKE.IsMsg p y) (len : x.length=y.length) (b : Bool) :
    outputsOne (PKE.ccaExp p I false b (test I x y))=
      prob (pairs p I (if b then y else x) x) (fun z => z.1=z.2) := by
  rw [experiment p I x y hx hy len b]
  simp [outputsOne,prob,PMF.toOuterMeasure_map_apply,Set.preimage]

theorem bound (p : PKE.Params) (I : Impl PKE.sig) (x y : W)
    (correct : PKE.Correct p I) (secure : PKE.CCASecure p I)
    (hx : PKE.IsMsg p x) (hy : PKE.IsMsg p y) (len : x.length=y.length) (diff : x≠y) :
    (2:ℝ)^p.secBits*(prob (pairs p I x x) (fun z => z.1=z.2))^2 ≤
      (9*HashExtensionProbe.budget (4*x.length+2) (I.machine PKE.Alg.enc).time : ℕ) := by
  have h := secure (test I x y)
  unfold IndistBits at h
  rw [bit p I x y hx hy len false,bit p I x y hx hy len true] at h
  simp only [Bool.false_eq_true,ite_false,ite_true,off_diagonal p I x y correct hx hy diff,sub_zero] at h
  apply h.trans
  exact_mod_cast (PKE.PublicEmbedding.extend_cost _).trans (Nat.mul_le_mul_left 9
    (HashExtensionProbe.estimate _ _ _ (4*x.length+2) (by simp [GGM.length_encodeTuple',←len];omega)
      (by simp [GGM.length_encodeTuple'];omega)))

private def alternate : W → W
  | [] => []
  | b::bs => (!b)::bs

/-- The honest AKE1 plaintext has a distinct equal-length alternative in the
CCA message domain when all lengths through plaintextBound g A.time are
covered. The competing plaintext need only be admissible for encryption. -/
theorem session_bound (g : AKEOneFlows.Config) (A : Machine 7)
    (domain : AKEClockDomains.Covers g.e.msgLens (AKEClockDomains.plaintextBound g A.time))
    (k id : W) (hk : k.length=g.keyLen) (hi : id.length≤A.time)
    (correct : PKE.Correct g.e g.E) (secure : PKE.CCASecure g.e g.E) :
    let x := encodeTuple [k,id]
    (2:ℝ)^g.e.secBits*(prob (pairs g.e g.E x x) (fun z => z.1=z.2))^2 ≤
      (9*HashExtensionProbe.budget (4*x.length+2) (g.E.machine PKE.Alg.enc).time : ℕ) := by
  intro x
  have size : x.length=2*(k.length+id.length)+2 := by
    simp [x,GGM.length_encodeTuple'];omega
  have hx : PKE.IsMsg g.e x := by apply domain; unfold AKEClockDomains.plaintextBound; omega
  have hl : x.length=(alternate x).length := by cases x <;> rfl
  have diff : x≠alternate x := by
    cases e : x with
    | nil => rw [e] at size; simp at size
    | cons b bs => cases b <;> simp [alternate]
  apply bound g.e g.E x (alternate x) correct secure hx _ hl diff
  change (alternate x).length∈g.e.msgLens
  exact hl ▸ hx

end Foundations.AKECipherCollision
