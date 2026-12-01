import Definitions.Def_Foundations_OkamotoPublicSample

/-! Put the same externally generated key into the hidden input fetch and
the private prover store before the five-channel source starts. -/
namespace Foundations.OkamotoHostKeys
open SigabaNeo Cslib DLog ShamirRoot OkamotoClockedInverter OkamotoPublicRouting
noncomputable def setupKey (P : ZpParams) (t : ℕ) := seq (OkamotoClockedInverter.setup P t) (splitKey P)
noncomputable def key (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (h : ZMod P.q) (ab : ZMod P.q × ZMod P.q) :=
  pub (P.elt h.val) ((Okamoto.model P v h).vword ((Okamoto.model P v h).linear 0 ab))
noncomputable def hidden (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (h : ZMod P.q) (ab : ZMod P.q × ZMod P.q) :=
  (Okamoto.model P v h).xword ab
theorem sample (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (t : ℕ) (h : ZMod P.q) :
    (setupKey P t).M.run (P.elt h.val)=(Okamoto.drawPair P.q t).map fun ab =>
      encodeTuple [key P v h ab,hidden P v h ab] := by
  change ((OkamotoClockedInverter.setup P t).M.andThenLin (splitKey P).M).run _=_
  rw [Machine.run_andThenLin,OkamotoClockedInverter.setup_run P v t h,PMF.bind_map,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext ab
  unfold key hidden
  exact split_run P (P.elt h.val) _ _ (ElGamalM.ElG.length_elt _) (SchnorrM.SchnorrImpl.length_grp ..) (by
    rw [Okamoto.Verify.xlen P v h ab];unfold Okamoto.Commit.pairLen pairLen SigmaShares.limbs2;omega)
end Foundations.OkamotoHostKeys
