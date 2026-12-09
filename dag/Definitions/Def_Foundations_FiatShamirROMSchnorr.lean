import Definitions.Def_Foundations_FiatShamirROMSigning
import Definitions.Def_Foundations_FiatShamirROMChaumPedersen

/-! # Programming Schnorr's signing oracle in the random oracle model
Boneh–Shoup Theorem 19.7, signing hybrid. All five Sigma algorithms use the
committed bounded Schnorr machines. The nonce and transcript error terms both
account for the finite fair-coin sampler. -/
namespace Foundations.FiatShamirROMSchnorr
open SigabaNeo Cslib DLog ROM FiatShamirROMProgramming SchnorrM.SchnorrImpl
open scoped ENNReal

theorem unpredictable (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ)
    (hc : 2^p.chalLen ≤ P.q) :
    Unpredictable (R := Schnorr.rel P) p (impl P p t) (FiatShamirROMChaumPedersen.atom P.q t) := by
  letI := Schnorr.fact_q hv
  intro x y _ u
  rw [(laws p t hv hc).commit,PMF.map_comp]
  have eq : ((NumberKit.expSampler P.q t).map (fun a => Schnorr.grp P (Schnorr.gen P ^ a).val)) =
      (LinearSigma.draw P.q t).map (LinearSigma.groupWord P hv) := by
    simp only [NumberKit.expSampler,LinearSigma.draw,PMF.map_comp,Function.comp_def]
    congr 1; funext a
    change Schnorr.grp P (Schnorr.gen P ^ (a.val % P.q)).val = Schnorr.grp P (Schnorr.gen P ^ (a.val : ZMod P.q).val).val
    rw [ZMod.val_natCast]
  change ((NumberKit.expSampler P.q t).map (fun a => Schnorr.grp P (Schnorr.gen P ^ a).val)) u ≤ _
  rw [eq]
  exact RandomOracle.map_comp_apply_le_of_injective (g := id) (LinearSigma.groupWord P hv).injective
    (fun r => by simpa only [PMF.map_id] using FiatShamirROMChaumPedersen.draw_atom (q := P.q) t r) u

def cap (P : ZpParams) (ps : Signature.Params) := 2*ps.msgLens.sup id + 2*P.width + 2

theorem fits (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (ps : Signature.Params)
    (t : ℕ) (hc : 2^p.chalLen ≤ P.q) (x : (Schnorr.rel P).X) (y : (Schnorr.rel P).Y)
    (m : Word) (hm : Signature.IsMsg ps m) (ts) (hts : ts ∈ (SigmaProtocol.commit p (impl P p t) x y).support) :
    (coordinate m ts.1).length ≤ cap P ps := by
  rw [(laws p t hv hc).commit] at hts
  obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hts
  have len := Finset.le_sup (f := id) (show m.length ∈ ps.msgLens from hm)
  change m.length ≤ ps.msgLens.sup id at len
  simp [coordinate,encodeTuple,Turing.MultiTapeTM.length_frame,length_grp,cap]
  omega
end Foundations.FiatShamirROMSchnorr

namespace Foundations.FiatShamirROMSchnorr
open SigabaNeo Cslib DLog ROM FiatShamirROMProgramming SchnorrM.SchnorrImpl Probability
open scoped ENNReal

/-- The signed ElGamal challenge proof hashes all three public group elements and the
commitment, as in Boneh–Shoup §19.9.2.1. This is the challenge-programming step of
Theorem 19.25. The extracted-batch decryption phase is a separate reduction. -/
theorem elgamal_challenge (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params)
    (t : ℕ) (hc : 2^p.chalLen ≤ P.q) (ht : P.q*2^p.secBits ≤ 2^t)
    (x : (Schnorr.rel P).X) (u v e : (Schnorr.rel P).Y) (xy : (Schnorr.rel P).rel x v)
    (s : ROM.State) :
    let R := Schnorr.rel P
    let I := impl P p t
    let label := encodeTuple [R.encY u,R.encY v,R.encY e]
    let h : ROM.Params := ⟨14*P.width+8,p.chalLen⟩
    CloseTo (real p I h x v s label) (simulated p I v s label)
      (s.table.length*FiatShamirROMChaumPedersen.atom P.q t + ((2:ℝ≥0∞)^p.secBits)⁻¹) := by
  intro R I label h
  apply (programming_step p I h rfl _ (unpredictable P hv p t hc) x v xy s label ?_).trans
  · rw [programmed_transcript]
    apply CloseTo.bind_right
    intro c hc'
    apply CloseTo.map
    exact fun E => ((Schnorr.specialSHVZK_of_laws hv ht (laws p t hv hc)).2 x v xy c
      (BitString.length_of_mem_support_uniformList hc') E).2
  · intro ts hts
    rw [(laws p t hv hc).commit] at hts
    obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hts
    have width (y : R.Y) : (R.encY y).length=P.width := length_grp _
    simp [coordinate,label,encodeTuple,Turing.MultiTapeTM.length_frame,width,length_grp,h]
    omega

end Foundations.FiatShamirROMSchnorr
