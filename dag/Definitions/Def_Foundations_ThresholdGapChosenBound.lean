import Definitions.Def_Foundations_ThresholdGapChosen

/-! The single-challenge generic gap reduction permits oracle calls on both
sides of the challenge. Its messages, associated data and post-challenge
continuation depend on the entire prechallenge interaction. -/
namespace Foundations.ThresholdGapChosenBound
open SigabaNeo Cslib Threshold ThresholdGapRoster ThresholdGapPKEPort ThresholdGapPKEEmbedding
open ThresholdGapPKEKeys (pub sec view)
open GenericThresholdDecC GenericThresholdDecC.Adaptive ThresholdGapChosen
open GenericThresholdDec (words sp)
open GenericThresholdSig (iid)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
noncomputable def real (L : Finset (Fin p.n)) (side : Bool) (A : Policy p) :=
  (iid (PKE.keyGen b E) p.n).bind fun ks => (pick p b E (sec p ks) (A (view p L ks))).bind fun u =>
    (SecretSharing.share (Z:=words) (sp p) S (u.1.msg side)).bind fun w =>
      ((GenericThresholdDec.components p b E (pub ks) u.1.tag w).map encodeTuple).bind fun c =>
        ProbOracleComp.runWith (oracle p.t L u.1.tag [] (actual b E (sec p ks))) (u.1.after c) L

theorem start (k : ℕ) (J L : Finset (Fin p.n)) (side : Bool) (A : Policy p) :
    game p b S E k 0 J L side A=(real p b S E L side A).map (observe J) := by
  simp only [game,ThresholdGapPKEBound.asReply,Hybrid.start,real,PMF.map_bind,PMF.bind_bind]

theorem midpoint (k : ℕ) (J L : Finset (Fin p.n)) (hj : J.card<p.t) (A : Policy p)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (priv : SecretSharing.Secure (Z:=words) (sp p) S) :
    game p b S E k p.n J L false A=game p b S E k p.n J L true A := by
  unfold game
  apply congrArg (PMF.bind _)
  funext ks
  apply congrArg (PMF.bind _)
  funext u
  simp only [ThresholdGapPKEBound.asReply,Hybrid.endpoint _ _ _ _ _ width _ _ _ _ (u.1.legalMsg false),
    Hybrid.endpoint _ _ _ _ _ width _ _ _ _ (u.1.legalMsg true),
    ThresholdGapSmallView.private_view p S priv J hj (u.1.msg false) (u.1.msg true)]

theorem same (k : ℕ) (J L : Finset (Fin p.n)) (j : Fin p.n) (hj : j∈J) (side : Bool) (A : Policy p) :
    game p b S E k j.val J L side A=game p b S E k (j.val+1) J L side A := by
  have eq (i : ℕ) (v : Word) : Hybrid.component k j.val (ids p J) i v=Hybrid.component k (j.val+1) (ids p J) i v := by
    by_cases h : i=j.val+1
    · simp [h,Hybrid.component,mem_ids,hj]
    · have e : i≤j.val ↔ i≤j.val+1 := by omega
      simp [Hybrid.component,e]
  simp only [game,hybrid,eq]

noncomputable def charge (k : ℕ) (J L : Finset (Fin p.n)) (side : Bool) (A : Policy p) :=
  ∑ j : Fin p.n,if j∈J then 0 else
    |(ordinary p b S E k j J L side A false true).toReal-(ordinary p b S E k j J L side A true true).toReal|

theorem path (k : ℕ) (J L : Finset (Fin p.n)) (sub : L⊆J) (side : Bool) (A : Policy p)
    (hc : PKE.Correct b E) (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (leg : Domain p b S) :
    |(game p b S E k 0 J L side A true).toReal-(game p b S E k p.n J L side A true).toReal|≤charge p b S E k J L side A := by
  let v := fun n => (game p b S E k n J L side A true).toReal
  have tel : (∑ j : Fin p.n,(v j.val-v (j.val+1)))=v 0-v p.n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => v i-v (i+1)) p.n,Finset.sum_range_sub']
  change |v 0-v p.n|≤_
  rw [←tel]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j∈J
  · simp [v,hj,same p b S E k J L j hj side A]
  · have h := embedding p b S E k j J L hj sub side A
    simp [v,hj,h false hc width leg,h true hc width leg]

theorem reduction (k : ℕ) (L : Finset (Fin p.n)) (hL : L.card<p.t) (A : Policy p)
    (hc : PKE.Correct b E) (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k)
    (leg : Domain p b S) (priv : SecretSharing.Secure (Z:=words) (sp p) S) :
    |((real p b S E L false A).map Prod.fst true).toReal-((real p b S E L true A).map Prod.fst true).toReal|≤
      ∑ J∈ThresholdGapRosterSum.sets p.n p.t,if L⊆J then
        charge p b S E k J L false A+charge p b S E k J L true A else 0 := by
  have part (side : Bool) := ThresholdGapRosterSum.partition (real p b S E L side A) p.t (by
    intro z hz
    obtain ⟨ks,_,h₁⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨u,_,h₂⟩ := (PMF.mem_support_bind_iff ..).mp h₁
    obtain ⟨w,_,h₃⟩ := (PMF.mem_support_bind_iff ..).mp h₂
    obtain ⟨c,_,h⟩ := (PMF.mem_support_bind_iff ..).mp h₃
    exact ThresholdGapRosterSum.support p.t L u.1.tag [] _ _ L hL z h)
  rw [part false,part true,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro J hJ
  have hj : J.card<p.t := (Finset.mem_filter.mp hJ).2
  by_cases sub : L⊆J
  · simp only [sub,ite_true,←start p b S E k]
    have zero := path p b S E k J L sub false A hc width leg
    have one := path p b S E k J L sub true A hc width leg
    rw [midpoint p b S E k J L hj A width priv] at zero
    rw [abs_sub_comm] at one
    exact (abs_sub_le _ _ _).trans (add_le_add zero one)
  · have miss' (side : Bool) : (real p b S E L side A).map (observe J)=PMF.pure false := by
      simp [real,PMF.map_bind,miss J L p.t _ [] _ _ L sub]
    simp [sub,miss',PMF.pure_apply]

end Foundations.ThresholdGapChosenBound
