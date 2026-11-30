import Definitions.Def_Foundations_Impl_GenericThresholdDec_Machine
import Definitions.Def_Foundations_Impl_GenericThresholdDec_Assemble

/-! # Correct routing of threshold reconstruction on honest ciphertexts -/
namespace Foundations.GenericThresholdDec
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open SigabaNeo
open GenericThresholdSig (Word Key iid_support)

theorem share_bound (p : ThresholdDec.Params) (I : Impl ThresholdDec.sig) (sks c d : Word) (J : Finset ℕ) (ws : List Word)
    (hw : ws ∈ (ThresholdDec.decAt p I sks c d J).support) :
    ∀ x ∈ ws, x.length ≤ (I.machine ThresholdDec.Alg.dec).time := by
  let sk := Threshold.sharesAt p.n sks J
  let fs := sk.map (fun k => ThresholdDec.dec p I k c d)
  have h := seq_get fs ws hw
  intro x hx
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hx
  let i : Fin fs.length := ⟨j,by omega⟩
  have hmem := h.2 i
  have e : ws.getD i [] = x := by simp [i,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,he]
  rw [e] at hmem
  have hsk : j < sk.length := by simpa [fs,i] using i.isLt
  have ef : fs[i] = ThresholdDec.dec p I sk[j] c d := List.getElem_map ..
  rw [ef] at hmem
  exact ElGamalR.length_out1_le _ _ _ _ _ hmem

theorem combine_law (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (ks : List Key) (hn : ks.length=p.n) (hk : ∀ k ∈ ks, k ∈ (PKE.keyGen b E).support)
    (m d : Word) (hm : ThresholdDec.IsMsg p m) (hd : ThresholdDec.IsAD p d) (c : Word)
    (hc : c ∈ (ThresholdDec.enc p (implementation p b S E) (pack ks).1 m d).support)
    (J : Finset ℕ) (hj : Threshold.IsIndexSet p.n p.t J) (xs : List Word) (hl : xs.length=p.t)
    (hx : xs.map (true :: ·) ∈ (ThresholdDec.decAt p (implementation p b S E) (pack ks).2.2 c d J).support) :
    ThresholdDec.combine p (implementation p b S E) (pack ks).2.1 c d J (xs.map (true :: ·)) =
      (SecretSharing.combine (Z:=words) (sp p) S J xs).map (true :: ·) := by
  let z := Bounds.size p b S E + (server p b S E).time
  have hnz : p.n ≤ z := by dsimp [z,Bounds.size];omega
  have htz := p.t_le.trans hnz
  have hp : (ThresholdDec.paramsWord p).length ≤ z := by dsimp [z,Bounds.size];omega
  have he : PKE.cost E ≤ z := by dsimp [z,Bounds.size];omega
  have ha := (Bounds.ad_le hd).trans hp
  have hpk := Bounds.keyvec_len b E ks z (hn ▸ hnz) he hk
  have hs := Bounds.sp_len p
  have hsp : (SecretSharing.paramsWord words (sp p)).length ≤ reconBound p b S E := by
    change _ ≤ Bounds.cap z; unfold Bounds.cap; nlinarith [Nat.zero_le (z*z)]
  have hjb : (encFinset J).length ≤ z*(2*z+1) := by
    apply (GenericThresholdSig.PackTape.tuple_len unary (J.sort (· ≤ ·)) z ?_).trans (Nat.mul_le_mul_right _ (by simpa [hj.2] using htz))
    intro i hi
    simpa [unary] using (Finset.mem_Icc.mp (hj.1 (show i ∈ J by simpa using hi))).2.trans hnz
  have hxb : (encodeTuple (xs.map (true :: ·))).length ≤ z*(2*z+1) := by
    apply tuple_bound _ _ _ (by simpa [hl] using htz)
    intro x h
    have g : x.length ≤ (server p b S E).time := share_bound p (implementation p b S E) (pack ks).2.2 c d J _ hx x h
    exact g.trans (Nat.le_add_left ..)
  rw [encryption_law _ _ _ _ _ _ _ hn hk hm hd,PMF.mem_support_bind_iff] at hc
  obtain ⟨w,_,hc⟩ := hc
  obtain ⟨cs,hcs,rfl⟩ := (PMF.mem_support_map_iff ..).mp hc
  have cg := Bounds.component_bounds p b E _ _ _ hcs
  have hc' := tuple_bound cs z z (cg.1 ▸ hnz) (fun x h => (cg.2 x h).trans he)
  have hi : (encodeTuple [ThresholdDec.paramsWord p,(pack ks).2.1,encodeTuple cs,d,encFinset J,encodeTuple (xs.map (true :: ·))]).length ≤ reconBound p b S E := by
    change (encodeTuple [ThresholdDec.paramsWord p,(pack ks).1,encodeTuple cs,d,encFinset J,encodeTuple (xs.map (true :: ·))]).length ≤ Bounds.cap z
    rw [GGM.length_encodeTuple'];simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    unfold Bounds.cap;nlinarith [Nat.zero_le (z*z)]
  unfold ThresholdDec.combine out1 Impl.run
  change ((((Reconstruct.machine p S (reconBound p b S E)).run _).map (decodeTuple 1)).map _) = _
  rw [Reconstruct.machine_run _ _ _ _ _ _ _ _ hl hsp hi,PMF.map_comp,PMF.map_comp]
  congr 1; funext x
  change (decodeTuple 1 (encodeTuple [true::x])).getD 0 [] = true::x
  rw [show 1 = [true::x].length by rfl,decodeTuple_encodeTuple];rfl

end Foundations.GenericThresholdDec
