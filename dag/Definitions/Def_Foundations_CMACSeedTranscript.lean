import Definitions.Def_Foundations_CMACNormalizedGame
import Definitions.Def_Foundations_HashComposeHybrid

/-! A seed-dependent CBC encoding agrees with an independent raw-message table on each transcript
whose recorded seed and distinct raw messages have distinct encoded addresses. -/
namespace Foundations.CMACSeedTranscript
open Cslib SigabaNeo EncodedPRF HashComposeTrace

def address {M X Y : Type} (z : X) (e : Y → M → X) (s : Y) : Option M → X
  | none => z
  | some m => e s m

def trial {M Y : Type} (a : Tree M Y) : Tree (Option M) Y :=
  .liftBind none fun _ => forward some a

def seedOf {M Y : Type} (d : Y) (v : View (Option M) Y) := (v.2.head?.map Prod.snd).getD d

theorem seed_read {M Y : Type} (d : Y) (f : Option M → Y) (a : Tree M Y) :
    seedOf d (record f (trial a))=f none := rfl

theorem atom {M X Y : Type} [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (z : X) (e : Y → M → X) (a : Tree M Y) (d : Y)
    (v : View (Option M) Y)
    (safe : Set.InjOn (address z e (seedOf d v)) (v.2.map Prod.fst).toFinset) :
    ((Probability.PMF.uniformOfFintype (X → Y)).map (fun g => record (g ∘ address z e (g z)) (trial a))) v =
      ((Probability.PMF.uniformOfFintype (Option M → Y)).map (fun f => record f (trial a))) v := by
  let s := seedOf d v
  refine Eq.trans ?_ (HashComposeTrace.atom (address z e s) (trial a) v safe)
  rw [PMF.map_apply,PMF.map_apply]
  apply tsum_congr
  intro g
  by_cases h : g z=s
  · rw [h]
  · have miss (u : Y) : v≠record (g ∘ address z e u) (trial a) := by
      intro hv
      apply h
      exact (congrArg (seedOf d) hv).symm
    simp only [miss,ite_false]

theorem switch {M X Y : Type} [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (z : X) (e : Y → M → X) (a : Tree M Y) (d : Y) :
    let R := (Probability.PMF.uniformOfFintype (X → Y)).map (fun g => record (g ∘ address z e (g z)) (trial a))
    let I := (Probability.PMF.uniformOfFintype (Option M → Y)).map (fun f => record f (trial a))
    |prob R (fun v => v.1=true)-prob I (fun v => v.1=true)|≤
      prob I (fun v => ¬Set.InjOn (address z e (seedOf d v)) (v.2.map Prod.fst).toFinset) := by
  intro R I
  apply HashComposeHybrid.difference
  intro v hv
  exact atom z e a d v (Classical.not_not.mp hv)
theorem output {M Y : Type} (f : Option M → Y) (a : Tree M Y) :
    (record f (trial a)).1=(transcript (f ∘ some) a).1 := by
  rw [show (record f (trial a)).1=(transcript f (trial a)).1 from congrArg Prod.fst (erases f _)]
  change (transcript f (forward some a)).1=_
  rw [forward_trace]

theorem security {n T : ℕ} (hn : 0<n) (r : List Bool)
    (a : Tree (Relay.WordLe T) (PrefixCBCExpansion.Block n)) (Q : ℕ)
    (limit : ∀ f,(transcript f a).2.length≤Q) :
    let z := CMACNormalizedGame.seed n (T/n)
    let e := CMACNormalizedGame.code (T:=T) hn r
    let I := (Probability.PMF.uniformOfFintype (Option (Relay.WordLe T) → PrefixCBCExpansion.Block n)).map
      (fun f => record f (trial a))
    let U := Probability.PMF.uniformOfFintype (PrefixCBCExpansion.Block n → PrefixCBCExpansion.Block n)
    let V := Probability.PMF.uniformOfFintype (Relay.WordLe T → PrefixCBCExpansion.Block n)
    |prob U (fun g => (transcript (fun q => PRF.wordFun n
      (CMACCallerCorrect.tag n hn r (CBCFixedInputs.raw g) q.val n)) a).1=true)-
      prob V (fun f => (transcript f a).1=true)|≤
      ((Q+1:ℕ):ℝ)^2*((T/n+1:ℕ):ℝ)^2/(2*2^n) + CMACPrefixLoss.loss (CMACNormalizedGame.test hn r a) +
      prob I (fun v => ¬Set.InjOn (address z e (seedOf 0 v)) (v.2.map Prod.fst).toFinset) := by
  intro z e I U V
  let D := Probability.PMF.uniformOfFintype (Crypto.CBCInput n (T/n+1) → PrefixCBCExpansion.Block n)
  let F := Probability.PMF.uniformOfFintype (Option (Relay.WordLe T) → PrefixCBCExpansion.Block n)
  let j : Relay.WordLe T ↪ Option (Relay.WordLe T) := ⟨some,Option.some_injective _⟩
  have project : F.map (fun f => f ∘ j)=V :=
    Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α:=PrefixCBCExpansion.Block n) j
  have left (g : Crypto.CBCInput n (T/n+1) → PrefixCBCExpansion.Block n) :
      (record (g ∘ address z e (g z)) (trial a)).1 = (transcript g (CMACNormalizedGame.test hn r a)).1 := by
    rw [output]
    change _=(transcript g (forward (e (g z)) a)).1
    rw [forward_trace];rfl
  have h := switch z e a (0 : PrefixCBCExpansion.Block n)
  dsimp only at h
  have score {X Z : Type} (P : PMF X) (f : X → Z) (b : Z → Prop) : prob (P.map f) b = prob P (fun x => b (f x)) := by
    unfold prob;rw [PMF.toOuterMeasure_map_apply];rfl
  rw [score,score] at h
  simp_rw [left,output] at h
  have ideal : prob F (fun f => (transcript (f ∘ some) a).1=true)=prob V (fun f => (transcript f a).1=true) := by
    rw [←project,score];rfl
  rw [ideal] at h
  exact (abs_sub_le _ (CMACPrefixLoss.win D (CMACNormalizedGame.test hn r a)) _).trans
    (add_le_add (CMACNormalizedGame.smooth hn r a Q limit) h)
end Foundations.CMACSeedTranscript
