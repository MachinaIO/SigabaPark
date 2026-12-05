import Definitions.Def_Foundations_GrayAddressCollision
import Definitions.Def_Foundations_CMACSeedTranscript

/-! Hidden-seed adaptive switching for the Gray-masked prefix phase of one-key PMAC.
Position zero and block zero are reserved for initialization. -/
namespace Foundations.GraySeedSwitch
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion HashComposeTrace CMACSeedTranscript
theorem switching {M : Type} [Fintype M] [DecidableEq M] {n : ℕ} {K : Type} [Field K]
    (e : Block n ≃+ K) (code : Option M ↪ Fin (2^n) × Block n)
    (zero : ∀ s,GrayAddressCollision.address e s (code none)=0)
    (a : Tree M (Block n)) (Q : ℕ) (cap : ∀ f,(transcript f a).2.length≤Q) :
    let A := fun s m => GrayAddressCollision.address e s (code (some m))
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (M → Block n)
    |prob U (fun g => (transcript (g ∘ A (g 0)) a).1=true)-
      prob V (fun f => (transcript f a).1=true)| ≤ ((Q+1).choose 2 : ℝ)/2^n := by
  classical
  intro A U V
  let S := Probability.PMF.uniformOfFintype (Block n)
  let D := Probability.PMF.uniformOfFintype (Option M → Block n)
  let I := D.map fun f => record f (trial a)
  let bad := fun v : View (Option M) (Block n) =>
    ¬Set.InjOn (address (0:Block n) A (seedOf 0 v)) ((v.2.map Prod.fst).toFinset : Set _)
  have pt (x y : Option M) (hne : x≠y) : prob S (fun s => address (0:Block n) A s x=address 0 A s y) ≤ 1/(2:ℝ)^n := by
    have id (s : Block n) (x : Option M) : address (0:Block n) A s x = GrayAddressCollision.address e s (code x) := by
      cases x with
      | none => exact (zero s).symm
      | some m => rfl
    simp_rw [id]
    exact GrayAddressCollision.pair e _ _ (code.injective.ne hne)
  have point (f : Option M → Block n) : prob S (fun s => bad (record (Function.update f none s) (trial a))) ≤
      ((Q+1).choose 2:ℝ)/2^n := by
    let xs := none::(transcript (f ∘ some) a).2.map some
    have he (s : Block n) : Function.update f none s ∘ some = f ∘ some := by funext x;simp [Function.comp_def]
    have path (s : Block n) : (record (Function.update f none s) (trial a)).2.map Prod.fst=xs := by
      refine (congrArg Prod.snd (erases (Function.update f none s) (trial a))).trans ?_
      change none::(transcript _ (forward some a)).2=_
      rw [forward_trace,he]
    simp only [bad,path,seed_read,Function.update_self]
    have h := HashComposeSecurity.collision S (address (0:Block n) A) _ pt xs.toFinset
    apply h.trans
    rw [mul_one_div];gcongr
    exact (List.toFinset_card_le xs).trans (by simpa [xs] using Nat.succ_le_succ (cap (f ∘ some)))
  have risk : prob I bad≤((Q+1).choose 2:ℝ)/2^n := by
    have up := Probability.PMF.uniformOfFintype_update (γ:=Block n) (none : Option M)
    have mix : (S.bind fun s => D.map (fun f => Function.update f none s)) =
        D.bind (fun f => S.map (fun s => Function.update f none s)) := by
      simp only [←PMF.bind_pure_comp];exact PMF.bind_comm ..
    unfold prob I D
    rw [PMF.toOuterMeasure_map_apply,←up,mix]
    apply (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)).mp
    apply Probability.PMF.toOuterMeasure_bind_le
    intro f
    change ((S.map fun s => Function.update f none s).toOuterMeasure _)≤_
    rw [PMF.toOuterMeasure_map_apply]
    exact (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)).mpr (point f)
  let inc : M ↪ Option M := ⟨some,Option.some_injective _⟩
  have project : D.map (fun f => f ∘ inc)=V :=
    Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α:=Block n) inc
  have h := (switch (0:Block n) A a (0:Block n)).trans risk
  have score {X Y : Type} (P : PMF X) (f : X → Y) (b : Y → Prop) : prob (P.map f) b=prob P (fun x => b (f x)) := by
    unfold prob;rw [PMF.toOuterMeasure_map_apply];rfl
  rw [score,score] at h
  simp_rw [output] at h
  rw [←project,score]
  exact h
end Foundations.GraySeedSwitch
