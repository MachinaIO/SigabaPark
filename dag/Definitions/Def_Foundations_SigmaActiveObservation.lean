import Definitions.Def_Foundations_SigmaActiveRealPlay

/-! # Reading the final native verdict from the recorded conversation
Strict decoding is checked at the verifier interface on all raw commitments and
responses, including malformed ones. Sampling one challenge is equivalent to
sampling the singleton challenge vector of the book impersonation experiment. -/
namespace Foundations.SigmaActiveObservation
open SigabaNeo Cslib Turing SchnorrID SigmaNativeFinalResume
open SigmaActiveFrozen (next execute)
abbrev W := List Bool
def invariant {C : Type} (c : C) (s : Session C) := ∀ a∈s.opened,a.2=c
private theorem step {C : Type} (enc : C → W) (check : W → C → W → Bool) (c : C)
    (q : Fin 5 × W) (s : Session C) (ok : invariant c s) : invariant c (next enc check c q s).2 := by
  unfold next
  split
  · simp [invariant]
  · split
    · split <;> exact ok
    · exact ok

theorem kept {C X : Type} (enc : C → W) (check : W → C → W → Bool) (c : C)
    (P : OracleComp Raw X) (s : Session C) (ok : invariant c s) :
    invariant c (execute enc check c P s).2 := by
  induction P using OracleComp.induction generalizing s with
  | pure a => exact ok
  | query_bind q k ih => exact ih _ _ (step enc check c q s ok)

open Classical in
noncomputable def reads {C X Y T Z : Type} (P : SigmaCompose.Protocol C X Y T Z)
    (codec : Codec C T Z) (y : Y) (t : W) (c : C) (z : W) :=
  (codec.commit t).isSome && (codec.response z).isSome &&
    decide (P.accept y ((codec.commit t).getD codec.t0) c ((codec.response z).getD codec.z0))

open Classical in
theorem judged {h : ℕ} {X Y T Z : Type} (P : SigmaCompose.Protocol (Chal h) X Y T Z)
    (A : Machine 5) (codec : Codec (Chal h) T Z) (enc : codec.enc=List.ofFn)
    (check : Y → W → Chal h → W → Bool) (y : Y) (s : Saved A) (c : Chal h)
    (judge : ∀ t e z,check y t e z=reads P codec y t e z) :
    SigmaActiveVerdict.scored (check y) (play A s List.ofFn (check y) c).1.2 =
      SigmaOrPublicComparison.won P A codec check y (some s) c := by
  let a := play A s List.ofFn (check y) c
  have mem : invariant c a.1.2 := by
    dsimp only [a]
    rw [(SigmaActiveFrozen.replay A s List.ofFn (check y) c).1]
    exact kept _ _ _ _ _ (by simp [invariant])
  have hist := (SigmaActiveFrozen.replay A s List.ofFn (check y) c).2
  simp only [SigmaOrPublicComparison.won,enc,hist]
  change SigmaActiveVerdict.scored (check y) a.1.2 = _
  rw [show play A s List.ofFn (check y) c=a from rfl]
  cases ho : a.1.2.opened with
  | none => simp [SigmaActiveVerdict.scored,ho]
  | some v =>
    obtain ⟨t,e⟩ := v
    have eq : e=c := mem (t,e) (by simp [ho])
    subst e
    cases hr : a.1.2.response with
    | none => simp [SigmaActiveVerdict.scored,ho,hr]
    | some z => simp [SigmaActiveVerdict.scored,ho,hr,judge,reads]

theorem vector {C : Type} [Fintype C] [Nonempty C] (f : C → Bool) :
    (Probability.PMF.uniformOfFintype C).map f =
      (Probability.PMF.uniformOfFintype (Fin 1 → C)).map (fun v => f (v 0)) := by
  let e : (Fin 1 → C) ≃ C := ⟨(· 0),fun c _ => c,fun v => funext fun i => congrArg v (Subsingleton.elim 0 i),fun _ => rfl⟩
  rw [←Probability.PMF.uniformOfFintype_map_equiv e,PMF.map_comp]
  rfl

theorem game {h : ℕ} {X Y T Z : Type} (P : SigmaCompose.Protocol (Chal h) X Y T Z)
    (A : Machine 5) (codec : Codec (Chal h) T Z) (enc : codec.enc=List.ofFn)
    (check : Y → W → Chal h → W → Bool) (y : Y) (judge : ∀ t e z,check y t e z=reads P codec y t e z)
    (d : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W) (G : W → W → W → Prop)
    (laws : IDDirectBridge.Laws d I h vk keep G) (law : ∀ t c z,check y t c z=true ↔ G t (List.ofFn c) z) :
    SigmaOrPublicForkEvent.activeWin d I vk sk A =
      (SigmaNativeProbeCapture.sampled A (IDClosedRewind.input d vk) (SigmaActiveRetirement.direct d I sk)).bind
        (fun s => (Probability.PMF.uniformOfFintype (Fin 1 → Chal h)).map
          (fun v => SigmaOrPublicComparison.won P A codec check y s (v 0))) := by
  rw [SigmaActivePhase.game]
  apply congrArg (PMF.bind _);funext s
  cases s with
  | none => exact (PMF.map_const ..).symm
  | some s =>
    rw [SigmaActiveRealPlay.terminal A s d I vk sk keep (check y) G laws law,vector]
    exact congrArg (fun f => (Probability.PMF.uniformOfFintype (Fin 1 → Chal h)).map f)
      (funext fun v => judged P A codec enc check y s (v 0) judge)
end Foundations.SigmaActiveObservation
