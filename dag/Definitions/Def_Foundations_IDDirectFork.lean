import Definitions.Def_Foundations_IDDirectEvents

/-! # Probability of two accepting distinct challenges in the real direct game
The one-run probability uses Machine.runWith against all three direct-game
channels. The two-run experiment shares the prefix through the first attempt. -/
namespace Foundations.IDDirectBridge
open SigabaNeo Cslib Turing MultiTapeMachine SchnorrID RewindKit CoinLog StopSim
open scoped ENNReal
def distinct : Option (W × W) → Option (W × W) → Bool
  | some v,some u => v.1 != u.1
  | _,_ => false
noncomputable def head (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (A : Machine 3) :=
  Split.splitRun (orec p I vk sk) stopQ (progOf p A vk) ({},none)
noncomputable def recorded (p : ID.Params) (I : Impl ID.sig) (vk sk : W) :=
  recO (orec p I vk sk) stopQ
noncomputable def heads (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (A : Machine 3) :=
  Split.splitRun (recorded p I vk sk) (stopR stopQ) (progOf p A vk) (({},none),none)
noncomputable def twice (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (A : Machine 3) :=
  (heads p I vk sk A).bind fun o =>
    let cont := Split.resume (recorded p I vk sk) o
    cont.bind fun x => cont.map fun x' => distinct (wd x) (wd x')
noncomputable def win (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (A : Machine 3) :=
  (A.runWith (odir p I vk sk) (IDClosedRewind.input p vk) {}).map (fun z => z.2.won)

theorem once (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (ℓ : ℕ) (keep : W → W)
    (good : W → W → W → Prop) (hl : Laws p I ℓ vk keep good) (A : Machine 3) :
    (Probability.Rewinding.once (head p I vk sk A) (fun _ => unifC ℓ)
      (Split.answer (orec p I vk sk) ansF (update keep)) (Split.okW winW) true).toReal =
      (win p I vk sk A true).toReal := by
  have H := Split.prob_eq_once (T:=Chal ℓ) (orec p I vk sk) stopQ ansF (update keep) winW
    (progOf p A vk) ({},none) (fun q sr k hk => IDDirectBridge.stop keep good hl sk q sr
      (inv_of_inr p I _ _ _ q sr k hk).1 (inv_of_inr p I _ _ _ q sr k hk).2)
    (fun x hx => won_of_inl p I _ _ _ x hx)
  unfold head unifC
  rw [←H,prob,win,Split.map_apply_true]
  have eq := runWith_orec_proj p I vk sk (progOf p A vk) (({},none):RState)
  change _=( (ProbOracleComp.runWith (odir p I vk sk) (progOf p A vk) {}).toOuterMeasure _).toReal
  rw [←eq,PMF.toOuterMeasure_map_apply]
  rfl

theorem two (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (ℓ : ℕ) (keep : W → W)
    (good : W → W → W → Prop) (hl : Laws p I ℓ vk keep good) (A : Machine 3) :
    Probability.Rewinding.twice (head p I vk sk A) (fun _ => unifC ℓ)
      (Split.answer (orec p I vk sk) ansF (update keep)) (Split.okW winW) = twice p I vk sk A := by
  rw [SchnorrID.twice_eq,twice,heads,recorded,splitRun_recO,PMF.bind_map,head]
  apply Probability.PMF.bind_congr_on_support
  intro o ho
  rcases o with ⟨a,s⟩ | ⟨q,s,k⟩
  · simp [liftO,Split.resume,Split.answer,Split.okW,distinct,wd]
  · obtain ⟨h0,hst⟩ := inv_of_inr p I _ _ _ q s k ho
    simp only [Function.comp_apply,liftO]
    rw [resume_recO_inr (orec p I vk sk) stopQ q s k hst,IDDirectBridge.stop keep good hl sk q s h0 hst,PMF.bind_map]
    simp only [Function.comp_apply,PMF.bind_bind,PMF.map_bind,Split.answer]
    congr 1;funext c
    rw [PMF.bind_comm]
    simp only [PMF.bind_map,PMF.map_comp,Function.comp_apply]
    congr 1;funext x
    congr 1;funext d
    congr 1;funext z
    cases a : winW x <;> cases b : winW z <;>
      simp [Split.okW,wd,distinct,winW] at a b ⊢ <;> simp [a,b,chOf_ansF,List.ofFn_inj]

    rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne]
    exact not_congr List.ofFn_injective.eq_iff.symm

theorem fork_bound (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (ℓ : ℕ) (keep : W → W)
    (good : W → W → W → Prop) (hl : Laws p I ℓ vk keep good) (A : Machine 3) :
    let ε := (win p I vk sk A true).toReal
    ε^2-ε/2^ℓ≤(twice p I vk sk A true).toReal := by
  have t := Probability.Rewinding.sq_sub_le_twice (head p I vk sk A)
    (Split.answer (orec p I vk sk) ansF (update keep) (T:=Chal ℓ)) (Split.okW winW)
  rw [show (Fintype.card (Chal ℓ):ℝ)=2^ℓ by simp [Chal],two p I vk sk ℓ keep good hl A,
    once p I vk sk ℓ keep good hl A] at t
  exact t
end Foundations.IDDirectBridge
