import Definitions.Def_Foundations_SigmaImpersonation
import Definitions.Def_Foundations_SigmaIdentification
import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrIdentification

/-! # Eavesdropped views in the tight repeated-impersonation game
Boneh–Shoup v0.6, Lemmas 19.8 and 19.17. Honest transcripts are jointly replaced
before rewinding. In the reduction the starting distribution requires only the
public key, independent prover simulation and the adversary's private randomness.
-/
namespace Foundations.RepeatedID
open Cslib SigmaCompose SigmaImpersonation SigmaIdentification Crypto.Protocols.SigmaProtocol
variable {C X Y T Z S : Type} [Fintype C] [Nonempty C] [DecidableEq C]
variable (P : Protocol C X Y T Z) (keys : PMF (X × Y)) (Q : ℕ)
abbrev Views (C T Z : Type) (Q : ℕ) := Fin Q → T × C × Z
variable (start : Y → Views C T Z Q → PMF S)

noncomputable def initial (views : X × Y → PMF (T × C × Z)) :=
  keys.bind fun k => (Probability.PMF.iid (views k) Q).bind fun v => (start k.2 v).map (k.2,·)

noncomputable def publicStart (y : Y) := (Probability.PMF.iid (simulateConversation P.sim y) Q).bind (start y)

theorem replace (h : P.HVZK) (valid : ∀ k∈keys.support,P.rel k.1 k.2) :
    initial keys Q start (fun k => (asSigma P).conversation k.1 k.2) =
      (keys.map Prod.snd).bind fun y => (publicStart P Q start y).map (y,·) := by
  rw [initial,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  simp only [Function.comp_apply,publicStart,PMF.map_bind]
  rw [(zk P h).conversation_eq (valid k hk)]
  rfl

theorem tight_eavesdrop (hs : P.Sound) (hz : P.HVZK) (valid : ∀ k∈keys.support,P.rel k.1 k.2)
    {r : ℕ} (A : Adversary C Y T Z S r) :
    let ε := (Probability.Forking.accept (initial keys Q start (fun k => (asSigma P).conversation k.1 k.2))
      (run P A) true).toReal
    let coins := (keys.map Prod.snd).bind fun y => (publicStart P Q start y).map (y,·)
    let extracted := (Probability.Forking.fork coins (run P A)).map (recover (r:=r) P)
    ε^2/r - ε/Fintype.card C ≤ (extracted.map (win P) true).toReal := by
  dsimp only
  rw [replace P keys Q start hz valid]
  exact tight P A hs _

noncomputable def liftProtocol {X Y T C Z : Type} (J : Crypto.Protocols.SigmaProtocol X Y T C Z)
    (rel : X → Y → Prop) (ex : Y → T → C → Z → C → Z → X) (sim : Y → C → PMF (T × Z)) :
    Protocol C X Y T Z where
  rel := rel
  prover x y := (J.commit x y).map fun ts => (ts.1,J.respond x y ts.2)
  accept := J.Accepts
  extract := ex
  sim := sim

theorem lift_zk {X Y T C Z : Type} (J : Crypto.Protocols.SigmaProtocol X Y T C Z)
    (R : X → Y → Prop) (ex : Y → T → C → Z → C → Z → X) (sim : Y → C → PMF (T × Z))
    (h : J.SpecialHVZK R sim) : (liftProtocol J R ex sim).HVZK := by
  refine ⟨h.accepts,?_⟩
  intro x y hxy c
  simpa only [liftProtocol,Protocol.view,PMF.map_comp,Function.comp_def,
    Crypto.Protocols.SigmaProtocol.transcript] using h.transcript_eq x y hxy c

section Schnorr
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
variable (ι : C ↪ ZMod q) (g : G)

noncomputable def schnorrP : Protocol C (ZMod q) G G (ZMod q) :=
  liftProtocol (schnorr ι g) (fun x y => x • g=y) (linearExtract ι)
    (linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod q) G g) id ι)

theorem schnorr_tight {r : ℕ} (Q : ℕ) (start : G → Views C G (ZMod q) Q → PMF S)
    (A : Adversary C G G (ZMod q) S r) :
    let P := schnorrP ι g
    let keys := schnorrKeyGen g
    let ε := (Probability.Forking.accept (initial keys Q start (fun k => (asSigma P).conversation k.1 k.2))
      (run P A) true).toReal
    let coins := (keys.map Prod.snd).bind fun y => (publicStart P Q start y).map (y,·)
    let logs := (Probability.Forking.fork coins (run P A)).map (recover (r:=r) P)
    ε^2/r - ε/Fintype.card C ≤ (logs.map (win P) true).toReal :=
  tight_eavesdrop (schnorrP ι g) (schnorrKeyGen g) Q start (schnorr_specialSoundness (ι:=ι) (g:=g))
    (lift_zk _ _ _ _ schnorr_specialHVZK) (fun _ => mem_support_schnorrKeyGen) A
end Schnorr
end Foundations.RepeatedID
