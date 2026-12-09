import Definitions.Def_Foundations_CramerShoup_RedTCRDriver

/-! # Collision probability of the concrete TCR reduction -/
namespace Foundations.CSM.TCRProof
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode SeedTrace CramerShoup
open InstalledCommit
variable (C : Comp)

private theorem average {S X Y : Type} (μ : PMF S) (f : S → PMF X) (g : S → PMF Y) (E : Set X) (F : Set Y)
    (h : ∀ s ∈ μ.support, (f s).toOuterMeasure E ≤ (g s).toOuterMeasure F) :
    (μ.bind f).toOuterMeasure E ≤ (μ.bind g).toOuterMeasure F := by
  rw [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply]
  apply ENNReal.tsum_le_tsum; intro s
  by_cases hs : s ∈ μ.support
  · exact mul_le_mul_right (h s hs) _
  · simp [(PMF.apply_eq_zero_iff μ s).mpr hs]

noncomputable def check (p : Seed) (w : Word) : PMF Bool :=
  if TCRHash.IsMsg C.pH w ∧ w ≠ WitnessRun.target C p.β p.γ then
    (TCRHash.hash C.pH C.hH p.r.s (WitnessRun.target C p.β p.γ)).bind fun d =>
      (TCRHash.hash C.pH C.hH p.r.s w).map fun e => decide (d=e)
  else PMF.pure false

open Classical in
theorem score (p : Seed) (w : Word) : check C p w =
    PMF.pure (decide (WinningWitness C p.r.s (WitnessRun.target C p.β p.γ) w)) := by
  classical
  unfold check WinningWitness
  by_cases hm : TCRHash.IsMsg C.pH w <;> by_cases he : w = WitnessRun.target C p.β p.γ <;>
    simp [hm,he,hash_eq_dig,eq_comm]

noncomputable def collision (b : Bool) (A : Machine 2) (p : Seed) :=
  run C b A p.α p.r p.β p.γ p.k (dqReal C p.α p.r p.β p.γ) (badColl C p.α p.r p.β p.γ)
noncomputable def result (b : Bool) (A : Machine 2) (p : Seed) :=
  ((WitnessDriver.core C A).runWith (TCRCore.oracle C b p) (view C p) ([],[])).bind fun z => check C p z.1

private theorem game_eq (b : Bool) (t : ℕ) (A : Machine 2) :
    let D := NumberKit.expSampler C.P.q t
    game C b A D D (fun _ _ => D) D (kReal C) (dqReal C) (badColl C) =
      (distribution C t).bind (collision C b A) := by
  simp only [distribution,game,PMF.bind_bind,PMF.bind_map,Function.comp_def,collision]

private theorem experiment (b : Bool) (t : ℕ) (A : Machine 2) (M : Machine 1)
    (hr : M.runWith (TCRHash.tcrOracle C.pH) (TCRHash.paramsWord C.pH) none =
      (distribution C t).bind fun p =>
        ((WitnessDriver.core C A).runWith (TCRCore.oracle C b p) (view C p) ([],[])).map
          (fun z => (z.1,committed C p))) :
    TCRHash.tcrExp C.pH C.hH M = (distribution C t).bind (result C b A) := by
  rw [TCRHash.tcrExp,hr,PMF.bind_bind]; apply congrArg; funext p; rw [PMF.bind_map]; rfl

open Classical in
private theorem score_event {S : Type} (P : PMF S) (W : S → Prop) (score : S → PMF Bool)
    (hs : ∀ z, score z = PMF.pure (decide (W z))) :
    P.toOuterMeasure {z | W z} = (P.bind score).toOuterMeasure {w | w = true} := by
  have h : P.bind score = P.map (fun z => decide (W z)) := by
    rw [← PMF.bind_pure_comp]; apply congrArg; exact funext hs
  rw [h,PMF.toOuterMeasure_map_apply]; apply congrArg P.toOuterMeasure; ext z; simp

private theorem conditional (b : Bool) (t : ℕ) (A : Machine 2) (p : Seed) (v : Valid C false t p)
    (hβ : p.β < C.P.q) (hγ : p.γ < C.P.q)
    (hm : ∀ a b : ℕ, a < C.P.q → b < C.P.q → TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b])) :
    (collision C b A p).toOuterMeasure flag ≤ (result C b A p).toOuterMeasure {w | w = true} := by
  unfold collision result
  apply (TCRCore.flag_le C b t p v A hβ hγ hm).trans_eq
  exact score_event _ (fun z : Word × Log => WinningWitness C p.r.s (WitnessRun.target C p.β p.γ) z.1)
    (fun z => check C p z.1) (fun z => score C p z.1)

private theorem of_experiment (b : Bool) (t : ℕ) (A : Machine 2) (M : Machine 1) (hv : C.P.Valid)
    (hd : C.pC.msgLens = C.p.msgLens)
    (hm : ∀ a b : ℕ, a < C.P.q → b < C.P.q → TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b]))
    (hr : TCRHash.tcrExp C.pH C.hH M = (distribution C t).bind (result C b A)) :
    TCRLaw C b A (NumberKit.expSampler C.P.q t) M := by
  unfold TCRLaw pr prob; rw [game_eq C b t A,hr]
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (ElGamal.outer_le_one _ _))
  apply average
  intro p hp
  obtain ⟨v,hβ,hγ⟩ := TCRDriver.valid C t hv hd p hp
  exact conditional C b t A p v hβ hγ hm

theorem law (b : Bool) (t : ℕ) (A : Machine 2) (hv : C.P.Valid) (hd : C.pC.msgLens = C.p.msgLens)
    (hm : ∀ a b : ℕ, a < C.P.q → b < C.P.q → TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b])) :
    TCRLaw C b A (NumberKit.expSampler C.P.q t) (RedTables.tcrM b C t A) :=
  of_experiment C b t A _ hv hd hm (experiment C b t A _ (TCRDriver.run C b t A hv hd hm))

end Foundations.CSM.TCRProof
