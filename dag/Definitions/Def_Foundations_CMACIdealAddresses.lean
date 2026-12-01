import Definitions.Def_Foundations_CMACSeedTranscript

/-! Charge the CBC prefix loss and all address collisions to a transcript produced by an independent random function on raw messages. -/
namespace Foundations.CMACIdealAddresses
open Cslib SigabaNeo Crypto EncodedPRF PrefixCBCExpansion HashComposeTrace CMACSeedTranscript
abbrev Input (T : ℕ) := Option (Relay.WordLe T)
def addresses {n T : ℕ} (hn : 0<n) (r : List Bool) (v : View (Input T) (Block n)) :=
  (v.2.map Prod.fst).map (address (CMACNormalizedGame.seed n (T/n)) (CMACNormalizedGame.code hn r) (seedOf 0 v))
def clash {n T : ℕ} (hn : 0<n) (r : List Bool) (v : View (Input T) (Block n)) :=
  ¬Set.InjOn (address (CMACNormalizedGame.seed n (T/n)) (CMACNormalizedGame.code hn r) (seedOf 0 v))
    (v.2.map Prod.fst).toFinset

theorem path {n T : ℕ} (hn : 0<n) (r : List Bool) (a : Tree (Relay.WordLe T) (Block n))
    (g : CBCInput n (T/n+1) → Block n) :
    let z := CMACNormalizedGame.seed n (T/n)
    let e := CMACNormalizedGame.code (T:=T) hn r
    addresses hn r (record (g ∘ address z e (g z)) (trial a)) = (transcript g (CMACNormalizedGame.test hn r a)).2 := by
  intro z e
  let f := g ∘ address z e (g z)
  have erased := congrArg Prod.snd (erases f (trial a))
  change (record f (trial a)).2.map Prod.fst = _ at erased
  rw [addresses,seed_read,erased]
  change (none::(transcript f (forward some a)).2).map _=z::(transcript g (forward (e (g z)) a)).2
  rw [forward_trace,forward_trace,List.map_cons,List.map_map]
  rfl

theorem bound {n T : ℕ} (hn : 0<n) (r : List Bool) (a : Tree (Relay.WordLe T) (Block n)) (Q : ℕ)
    (limit : ∀ f,(transcript f a).2.length≤Q) :
    let I := (Probability.PMF.uniformOfFintype (Input T → Block n)).map (fun f => record f (trial a))
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Relay.WordLe T → Block n)
    |prob U (fun g => (transcript (fun q => PRF.wordFun n
      (CMACCallerCorrect.tag n hn r (CBCFixedInputs.raw g) q.val n)) a).1=true)-
      prob V (fun f => (transcript f a).1=true)| ≤
      ((Q+1:ℕ):ℝ)^2*((T/n+1:ℕ):ℝ)^2/(2*2^n) +
      prob I (fun v => RandomPrefixGuard.Bad CMACPrefixLoss.rel (addresses hn r v)) + 2*prob I (clash hn r) := by
  intro I U V
  let z := CMACNormalizedGame.seed n (T/n)
  let e := CMACNormalizedGame.code (T:=T) hn r
  let D := Probability.PMF.uniformOfFintype (CBCInput n (T/n+1) → Block n)
  let R := D.map (fun g => record (g ∘ address z e (g z)) (trial a))
  let b := fun v : View (Input T) (Block n) => RandomPrefixGuard.Bad CMACPrefixLoss.rel (addresses hn r v)
  have h : |prob R b-prob I b|≤prob I (clash hn r) := by
    apply HashComposeHybrid.difference
    intro v hv
    exact CMACSeedTranscript.atom z e a 0 v (Classical.not_not.mp hv)
  have loss : prob R b = CMACPrefixLoss.loss (CMACNormalizedGame.test hn r a) := by
    unfold prob R CMACPrefixLoss.loss
    rw [PMF.toOuterMeasure_map_apply]
    congr 2
    ext g
    change RandomPrefixGuard.Bad CMACPrefixLoss.rel _ ↔ RandomPrefixGuard.Bad CMACPrefixLoss.rel _
    rw [path]
  rw [loss] at h
  have hh := CMACSeedTranscript.security hn r a Q limit
  dsimp only at hh
  change |_ - _|≤_+_+prob I (clash hn r) at hh
  change |_ - _|≤_+prob I b+2*prob I (clash hn r)
  linarith [(abs_le.mp h).2]
end Foundations.CMACIdealAddresses
