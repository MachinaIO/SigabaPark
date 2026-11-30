import Definitions.Def_Foundations_PreimageSigma
import Definitions.Def_Foundations_SigmaCompose
import Mathlib.Data.ZMod.Units

/-! # Typed Sigma protocols for homomorphic preimages and RSA roots

The honest prover samples its randomness and sends its commitment before the challenge.
The GQ verifier and witness extractor use the public exponent and the modulus.
-/
namespace Foundations.PreimageSigma
open Cslib SigmaCompose

variable {G H : Type} [CommGroup G] [Fintype G] [CommGroup H]

noncomputable def protocol (f : G →* H) (N : ℕ) (ex : H → G → G → ℕ → ℕ → G) :
    Protocol (Fin N) G H H G where
  rel x y := f x=y
  prover x _ := (Probability.PMF.uniformOfFintype G).map fun r =>
    (f r,fun c => response r x c.val)
  accept y t c z := Accept f y t c z
  extract y _ c z d w := ex y z w c d
  sim y c := (Probability.PMF.uniformOfFintype G).map (simPair f y c.val)

theorem protocol_hvzk (f : G →* H) (N : ℕ) (ex : H → G → G → ℕ → ℕ → G) :
    (protocol f N ex).HVZK := by
  constructor
  · intro y c a ha
    rw [show (protocol f N ex).sim y c = (Probability.PMF.uniformOfFintype G).map _ from rfl,
      PMF.mem_support_map_iff] at ha
    obtain ⟨z,_,rfl⟩ := ha
    exact sim_accept f y c z
  · rintro x _ rfl c
    simpa only [Protocol.view,protocol,PMF.map_comp,Function.comp_def] using simulate f x c.val

noncomputable def homP (f : G →* H) (N : ℕ) :=
  protocol f N (fun _ z w c d => extract z w c d (Nat.card H))

theorem hom_laws (f : G →* H) (N : ℕ) (hb : N ≤ (Nat.card G*Nat.card H).minFac) :
    (homP f N).Correct ∧ (homP f N).Sound ∧ (homP f N).HVZK := by
  have hv := protocol_hvzk f N (fun _ z w c d => extract z w c d (Nat.card H))
  exact ⟨Protocol.correct_of_hvzk _ hv,fun _ _ c _ d _ hn => extract_spec f c d hn hb,hv⟩

noncomputable def gq (n e : ℕ) [NeZero n] :=
  protocol (power (ZMod n)ˣ e) e (fun y z w c d => rsaExtract y z w e c d)

theorem gq_laws (n e : ℕ) [NeZero n] (hp : e.Prime) :
    (gq n e).Correct ∧ (gq n e).Sound ∧ (gq n e).HVZK := by
  have hv := protocol_hvzk (power (ZMod n)ˣ e) e (fun y z w c d => rsaExtract y z w e c d)
  exact ⟨Protocol.correct_of_hvzk _ hv,fun _ _ c _ d _ hn => rsa_extract_spec hp c d hn,hv⟩

theorem gq_public_key (n e : ℕ) [NeZero n] (h : (Nat.card (ZMod n)ˣ).Coprime e) :
    (Probability.PMF.uniformOfFintype (ZMod n)ˣ).map (fun x => x^e) =
      Probability.PMF.uniformOfFintype (ZMod n)ˣ :=
  Probability.PMF.uniformOfFintype_map_equiv (powCoprime h)
end Foundations.PreimageSigma
