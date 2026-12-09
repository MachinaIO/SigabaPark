import Definitions.Def_Foundations_Impl_DDHOT

/-!
# Privacy hybrids for Figure 23.17

Fixing the sender's coins fixes the first exponent δ. Uniform receiver exponents
then give identical request distributions for either choice. For the other privacy
direction, replace the Diffie-Hellman product δβ by an independent uniform exponent.
Even conditional on the receiver's coins, δ and β, the resulting reply distribution
depends only on the selected bit. These exact identities concern ideal uniform draws.
-/
namespace Foundations.DDHOT

/-- Exponents for the third message when the supplied DDH triple has exponents
δ, β, z. Only the first two group elements appear outside the ciphertext pads. -/
def hybridReply (P : DLog.ZpParams) (σ i j : Bool) (α β z : ZMod P.q) : List Bool :=
  let a := α * β
  let other := z - a
  response P β (mask P 1 (if σ then other else a) i)
    (mask P 1 (if σ then a else other) j)

theorem hybridReply_real (P : DLog.ZpParams) (σ i j : Bool) (δ α β : ZMod P.q) :
    hybridReply P σ i j α β (δ * β) =
      response P β (mask P (pair P σ δ α).1 β i) (mask P (pair P σ δ α).2 β j) := by
  cases σ <;> simp [hybridReply, mask, pair, sub_mul]

open Cslib Cslib.Probability SigabaNeo

theorem views_eq (P : DLog.ZpParams) (secBits t : ℕ) (I : Impl OT.sig)
    (h : Laws P secBits t I) (σ i j : Bool) :
    OT.senderView (params secBits t) I [i] [j] σ =
      (uniformWord (2*t)).bind (fun s => (uniformWord t).map fun r =>
        encodeTuple [[i], [j], s, request P (pair P σ (scalar P (s.take t)) (scalar P r))]) ∧
    OT.receiverView (params secBits t) I [i] [j] σ =
      (uniformWord (2*t)).bind (fun s => (uniformWord t).map fun r =>
        let δ := scalar P (s.take t)
        let β := scalar P (s.drop t)
        encodeTuple [encBit σ, r, elt P δ, hybridReply P σ i j (scalar P r) β (δ * β)]) := by
  constructor <;>
    simp only [OT.senderView, OT.receiverView, OT.exec, PMF.map_bind] <;>
    apply Probability.PMF.bind_congr_on_support <;> intro s hs <;>
    rw [PMF.map] <;> apply Probability.PMF.bind_congr_on_support <;> intro r hr <;>
    have hs' := BitString.length_of_mem_support_uniformList hs <;>
    have hr' := BitString.length_of_mem_support_uniformList hr <;>
    simp only [OT.run, h.s1 i j s hs', h.r1 σ r _ hr', h.s2 i j s _ hs',
      h.r2 σ r _ _ _ _ hr', PMF.pure_bind, PMF.pure_map, Function.comp_apply, hybridReply_real]

theorem uniform_request_eq (P : DLog.ZpParams) [NeZero P.q] (δ : ZMod P.q) :
    (PMF.uniformOfFintype (ZMod P.q)).map (fun α => request P (pair P false δ α)) =
      (PMF.uniformOfFintype (ZMod P.q)).map (fun α => request P (pair P true δ α)) := by
  let e : ZMod P.q ≃ ZMod P.q :=
    ⟨(δ - ·), (δ - ·), fun x => by simp, fun x => by simp⟩
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  congr 1
  funext α
  simp [e, Function.comp_def, pair]

theorem ideal_reply_eq (P : DLog.ZpParams) [NeZero P.q] (σ i j i' j' : Bool)
    (h : (if σ then j else i) = (if σ then j' else i')) (α β : ZMod P.q) :
    (PMF.uniformOfFintype (ZMod P.q)).map (hybridReply P σ i j α β) =
      (PMF.uniformOfFintype (ZMod P.q)).map (hybridReply P σ i' j' α β) := by
  let off : Bool → ZMod P.q := fun b => if b then 1 else 0
  let k := off (if σ then i else j) - off (if σ then i' else j')
  let e : ZMod P.q ≃ ZMod P.q :=
    ⟨(· + k), (· - k), fun x => by simp, fun x => by simp⟩
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  congr 1
  funext z
  cases σ <;> simp at h <;> subst_vars <;>
    simp [Function.comp_def, hybridReply, e, k, off, mask] <;> congr 1 <;> ring

end Foundations.DDHOT
