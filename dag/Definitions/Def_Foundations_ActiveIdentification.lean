import Definitions.Def_Foundations_SigmaProbe
import Definitions.Def_Foundations_SigmaOrActive
import Definitions.Def_Foundations_OkamotoActive

/-! # Active OR and Okamoto reductions with concurrent probes
Boneh–Shoup v0.6, Theorems 19.22–19.23, pp. 793–795. The verifier
chooses challenges after observing commitments and can interleave its sessions.
The OR inverter receives a fresh public key, and the discrete-log inverter
receives a uniform group element. -/
namespace Foundations.ActiveIdentification
open Cslib Probability SigmaCompose SigmaImpersonation SigmaProbe
open Crypto.Protocols.SigmaProtocol
variable {C X Y T Z S R : Type} [Fintype C] [DecidableEq C]

theorem or_inversion [AddCommGroup C] (P : Protocol C X Y T Z) (A : SigmaOrActive.Attack C Y T Z S)
    (keys : PMF (X × Y)) (hs : P.Sound) (hv : P.HVZK) (valid : ∀ k∈keys.support,P.rel k.1 k.2)
    (n : ℕ) (rng : Y × Y → PMF R) (D : Y × Y → R → List (Session C (T × T) (C × Z × Z)) → PMF S)
    (single : ∀ y s, Legal (D y s)) :
    let probe := output (orP P P) n rng D
    let ε := (Forking.accept ((Probability.PMF.uniformOfFintype Bool).bind (SigmaOrActive.coins keys probe))
      (run (orP P P) A) true).toReal
    (ε^2-ε/Fintype.card C)/2 ≤ (SigmaOrActive.game P A keys probe true).toReal := by
  apply SigmaOrActive.honest_inversion _ _ _ _ hs valid
  intro l r hl hr
  exact independent _ (or_hvzk P P hv hv) n rng D single _ _ _ hl hr

variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
variable [Nonempty C] (ι : C ↪ ZMod q) (g : G)
theorem okamoto_hvzk : (OkamotoActive.protocol ι g).HVZK := by
  constructor
  · intro y c a ha
    exact (okamoto_specialHVZK (ι:=ι) (g:=g) (h:=y.1)).accepts y.2 c a ha
  · intro w y hw c
    simpa only [OkamotoActive.protocol,Protocol.view,PMF.map_comp,Function.comp_def,
      Cslib.Crypto.Protocols.SigmaProtocol.transcript] using
      (okamoto_specialHVZK (ι:=ι) (g:=g) (h:=y.1)).transcript_eq w y.2 hw c

theorem okamoto_inversion [Fintype G] (gen : Function.Bijective (fun a : ZMod q => a • g))
    (A : OkamotoActive.Attack C G S q) (n : ℕ) (rng : G × G → PMF R)
    (D : G × G → R → List (Session C G (OkamotoActive.W q)) → PMF S) (single : ∀ y s,Legal (D y s)) :
    let P := OkamotoActive.protocol ι g
    let probe := output P n rng D
    let ε := (Forking.accept ((Probability.PMF.uniformOfFintype (ZMod q)).bind (OkamotoActive.coins g probe))
      (run P A) true).toReal
    (ε^2-ε/Fintype.card C)*(1-1/(q:ℝ)) ≤
      (((Probability.PMF.uniformOfFintype G).bind fun h =>
        (OkamotoActive.inverter ι g A probe h).map fun o => o.any fun d => decide (d • g=h)) true).toReal := by
  let probe := output (OkamotoActive.protocol ι g) n rng D
  have result := OkamotoActive.honest_inversion ι g A probe gen.1
    (independent _ (okamoto_hvzk ι g) n rng D single)
  have he : OkamotoActive.bases (q:=q) g = Probability.PMF.uniformOfFintype G :=
    Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ gen)
  simpa only [OkamotoActive.game,he,probe] using result
end Foundations.ActiveIdentification
