import Definitions.Def_Foundations_ThresholdGapPKEKeys
import Definitions.Def_Foundations_ThresholdGapRosterSum

/-! Concrete AD-only single-challenge gap reduction for generic threshold
encryption. The adversary receives the public key and corrupt keys, the
challenge ciphertext, and adaptive individual recipient decryptions. The
loss enumerates final rosters of size less than t and honest challenge slots.
All underlying advantages are evaluated with a fresh ordinary PKE key. -/
namespace Foundations.ThresholdGapPKEBound
open SigabaNeo Cslib Threshold ThresholdGapRoster ThresholdGapPKEPort ThresholdGapPKEEmbedding ThresholdGapPKEKeys
open GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
open GenericThresholdSig (iid)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

noncomputable def real (L : Finset (Fin p.n)) (m d : Word) (A : Adversary p.n) :=
  (iid (PKE.keyGen b E) p.n).bind fun ks => (SecretSharing.share (Z:=words) (sp p) S m).bind fun w =>
    ((GenericThresholdDec.components p b E (pub ks) d w).map encodeTuple).bind fun c =>
      ProbOracleComp.runWith (oracle p.t L d [] (actual b E (sec p ks))) (A (view p L ks) c) L

theorem asReply (k cut : ℕ) (J L : Finset (Fin p.n)) (pk m d : Word) (sk : Fin p.n → Word)
    (A : Word → Program p.n Word Word Word Bool) :
    hybrid p b S E k cut J L pk m d sk A=(Hybrid.reply p b S E k cut (ids p J) pk m d).bind
      (fun c => (ProbOracleComp.runWith (oracle p.t L d [] (actual b E sk)) (A c) L).map (observe J)) := by
  simp only [hybrid,Hybrid.reply,PMF.bind_bind,PMF.bind_map,Function.comp_def]

theorem start (k : ℕ) (J L : Finset (Fin p.n)) (m d : Word) (A : Adversary p.n) :
    game p b S E k 0 J L m d A=(real p b S E L m d A).map (observe J) := by
  simp only [game,asReply,Hybrid.start,real,PMF.map_bind,PMF.bind_bind]

theorem midpoint (k : ℕ) (J L : Finset (Fin p.n)) (hj : J.card<p.t) (m₀ m₁ d : Word) (A : Adversary p.n)
    (h₀ : ThresholdDec.IsMsg p m₀) (h₁ : ThresholdDec.IsMsg p m₁)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (priv : SecretSharing.Secure (Z:=words) (sp p) S) :
    game p b S E k p.n J L m₀ d A=game p b S E k p.n J L m₁ d A := by
  simp only [game,asReply,Hybrid.endpoint _ _ _ _ _ width _ _ _ _ h₀,Hybrid.endpoint _ _ _ _ _ width _ _ _ _ h₁,
    ThresholdGapSmallView.private_view p S priv J hj m₀ m₁]

theorem same (k : ℕ) (J L : Finset (Fin p.n)) (j : Fin p.n) (hj : j∈J) (m d : Word) (A : Adversary p.n) :
    game p b S E k j.val J L m d A=game p b S E k (j.val+1) J L m d A := by
  have eq (i : ℕ) (v : Word) : Hybrid.component k j.val (ids p J) i v=Hybrid.component k (j.val+1) (ids p J) i v := by
    by_cases h : i=j.val+1
    · simp [h,Hybrid.component,mem_ids,hj]
    · have e : i≤j.val ↔ i≤j.val+1 := by omega
      simp [Hybrid.component,e]
  simp only [game,hybrid,eq]

noncomputable def advantage (k : ℕ) (j : Fin p.n) (J L : Finset (Fin p.n)) (m d : Word) (A : Adversary p.n) :=
  |(ordinary p b S E k j J L m d A false true).toReal-(ordinary p b S E k j J L m d A true true).toReal|

noncomputable def charge (k : ℕ) (J L : Finset (Fin p.n)) (m d : Word) (A : Adversary p.n) :=
  ∑ j : Fin p.n,if j∈J then 0 else advantage p b S E k j J L m d A

theorem path (k : ℕ) (J L : Finset (Fin p.n)) (sub : L⊆J) (m d : Word) (A : Adversary p.n)
    (hc : PKE.Correct b E) (hm : ThresholdDec.IsMsg p m) (hd : ThresholdDec.IsAD p d)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (leg : Domain p b S) :
    |(game p b S E k 0 J L m d A true).toReal-(game p b S E k p.n J L m d A true).toReal|≤charge p b S E k J L m d A := by
  let v := fun n => (game p b S E k n J L m d A true).toReal
  have telescope : (∑ j : Fin p.n,(v j.val-v (j.val+1)))=v 0-v p.n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => v i-v (i+1)) p.n,Finset.sum_range_sub']
  change |v 0-v p.n|≤_
  rw [←telescope]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j∈J
  · simp [v,hj,same p b S E k J L j hj m d A]
  · have h := embedding p b S E k j J L hj sub m d A
    simp [v,hj,advantage,h false hc hm hd width leg,h true hc hm hd width leg]

theorem reduction (k : ℕ) (L : Finset (Fin p.n)) (hL : L.card<p.t) (m₀ m₁ d : Word) (A : Adversary p.n)
    (hc : PKE.Correct b E) (h₀ : ThresholdDec.IsMsg p m₀) (h₁ : ThresholdDec.IsMsg p m₁) (hd : ThresholdDec.IsAD p d)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (leg : Domain p b S)
    (priv : SecretSharing.Secure (Z:=words) (sp p) S) :
    |((real p b S E L m₀ d A).map Prod.fst true).toReal-((real p b S E L m₁ d A).map Prod.fst true).toReal|≤
      ∑ J∈ThresholdGapRosterSum.sets p.n p.t,if L⊆J then
        charge p b S E k J L m₀ d A+charge p b S E k J L m₁ d A else 0 := by
  have part (m : Word) := ThresholdGapRosterSum.partition (real p b S E L m d A) p.t (by
    intro z hz
    obtain ⟨ks,_,h₁⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨w,_,h₂⟩ := (PMF.mem_support_bind_iff ..).mp h₁
    obtain ⟨c,_,h⟩ := (PMF.mem_support_bind_iff ..).mp h₂
    exact ThresholdGapRosterSum.support p.t L d [] _ _ L hL z h)
  rw [part m₀,part m₁,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro J hJ
  have hj : J.card<p.t := (Finset.mem_filter.mp hJ).2
  by_cases sub : L⊆J
  · simp only [sub,ite_true,←start p b S E k]
    have zero := path p b S E k J L sub m₀ d A hc h₀ hd width leg
    have one := path p b S E k J L sub m₁ d A hc h₁ hd width leg
    rw [midpoint p b S E k J L hj m₀ m₁ d A h₀ h₁ width priv] at zero
    rw [abs_sub_comm] at one
    exact (abs_sub_le _ _ _).trans (add_le_add zero one)
  · have miss' (m : Word) : (real p b S E L m d A).map (observe J)=PMF.pure false := by
      simp [real,PMF.map_bind,miss J L p.t d [] _ _ L sub]
    simp [sub,miss',PMF.pure_apply]

end Foundations.ThresholdGapPKEBound
