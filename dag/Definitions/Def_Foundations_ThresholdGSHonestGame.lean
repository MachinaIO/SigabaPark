import Definitions.Def_Foundations_ThresholdGSCompleteTape

/-! The honest-key specialization reconstitutes the actual verification
keys and all partial decryptions for an independently sampled Shamir tail.
Encryption, validation and rejection may keep shared adaptive host state. -/
namespace Foundations.ThresholdGSHonestGame
open SigabaNeo Cslib Probability Cslib.Probability.PMF Cslib.Crypto.Protocols.SecretSharing
open ThresholdElGamalFull PrimeShamirTapeSchemes
open scoped ENNReal
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)
abbrev W := List Bool
noncomputable def view (w b : ℕ) (g : H) (a : ZMod q) (r : Shamir.Randomness p) :=
  encodeTuple [encodeTuple ((List.finRange N).map fun i => ThresholdRSAUnitTape.word w (power g (Shamir.share p r a i)).val),
    pack b (fun j => Shamir.share p r a (num j)),ThresholdRSAUnitTape.word w (power g a).val]
variable {τ : Type}
noncomputable def decrypt (a : ZMod q) (D : W → StateT τ PMF (H × Bool)) (z : W) (s : τ) :=
  (D z s).map fun v => ((v.1.1,if v.1.2 then some (power v.1.1 a) else none),v.2)
noncomputable def ideal (w : ℕ) (r : Shamir.Randomness p) (a : ZMod q) (E : W → StateT τ PMF W) (D : W → StateT τ PMF (H × Bool))
    (z : Fin 2 × W) (s : τ) := if z.1=0 then E z.2 s else
  (D z.2 s).map (fun v => (ThresholdGSVectorGame.serialize H w
    (fun i => if v.1.2 then some (power v.1.1 (Shamir.share p r a i)) else none),v.2))

theorem game (w b t h : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (order : ∀ v : H,v^q=1) (g : H) (hL : L.card=p.threshold)
    (E : H → W → StateT τ PMF W) (D : H → W → StateT τ PMF (H × Bool)) (A : Machine 2) (s : τ)
    (bound : ∀ pk c st v,v∈(E pk c st).support → v.1.length≤h) :
    CloseTo ((uniformOfFintype (ZMod q)).bind fun a =>
      let pk := power g a
      (ThresholdGSCompleteTape.machine p L num w b t h g.val A).runWith
        (ThresholdGSOracleTape.host H (E pk) (decrypt H a (D pk)) (ThresholdGSOracleTape.reply H w))
        (encodeTuple [ThresholdRSAUnitTape.word w pk.val]) s)
      ((uniformOfFintype (ZMod q)).bind fun a => (uniformOfFintype (Shamir.Randomness p)).bind fun r =>
        A.runWith (ideal H p w r a (E (power g a)) (D (power g a))) (view H p L num w b g a r) s)
      (p.threshold*((q:ℝ≥0∞)/2^t)) := by
  apply CloseTo.bind_right
  intro a _
  let pk := power g a
  have approx := ThresholdGSCompleteTape.game H p L num w b t h hw hn hb order g pk hL a
    (E pk) (decrypt H a (D pk)) A s (bound pk)
  have vkeq (r : Shamir.Randomness p) :
      ThresholdGSInternalSetup.initial p L num w b g.val pk.val (fun j => Shamir.share p r a j)=view H p L num w b g a r := by
    have point (i : Fin N) : publicShares p L g.val pk.val (fun j => Shamir.share p r a j) i =
        (power g (Shamir.share p r a i)).val := by
      simpa [power,pk] using publicShares_real p L hL g.val (congrArg Subtype.val (order g)) a r i
    simp only [ThresholdGSInternalSetup.initial,point,view,Function.comp_def,pk]
  have heq (r : Shamir.Randomness p) : ThresholdGSOracleTape.host H (E pk) (decrypt H a (D pk))
      (fun v u => ThresholdGSVectorGame.serialize H w (fun i => u.map fun z => publicShares p L v z (fun j => Shamir.share p r a j) i))
      =ideal H p w r a (E pk) (D pk) := by
    funext z st
    unfold ThresholdGSOracleTape.host ideal
    split
    · rfl
    · simp only [decrypt,PMF.map_comp,Function.comp_def]
      apply congrArg (fun f => (D pk z.2 st).map f)
      funext v
      cases v.1.2 <;> simp [*,publicShares_real p L hL _ (order _) a r]
  simpa only [vkeq,heq] using approx

end Foundations.ThresholdGSHonestGame
