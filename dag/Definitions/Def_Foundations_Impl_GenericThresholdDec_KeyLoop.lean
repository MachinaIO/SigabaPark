import Definitions.Def_Foundations_Impl_GenericThresholdSig_KeyLoop
import Definitions.Def_Foundations_Impl_GenericThresholdDec

/-! # Connecting the shared independent-key loop to the threshold key-generation laws

The output processor receives the base key generator's framed input and its
framed raw machine outputs. The raw outputs are decoded using the primitive's
two-output convention, including the default empty pair for malformed output.
-/
namespace Foundations.GenericThresholdDec.KeyLoop
open SigabaNeo GenericThresholdSig Turing

noncomputable def readKey (w : Word) : Key :=
  ((decodeTuple 2 w).getD 0 [],(decodeTuple 2 w).getD 1 [])

theorem iid_raw (μ : PMF Word) (n : ℕ) :
    (Threshold.seqPMF (List.replicate n μ)).map (List.map readKey) = iid (μ.map readKey) n := by
  induction n with
  | zero => simp [Threshold.seqPMF,iid,PMF.pure_map]
  | succ n ih =>
    rw [List.replicate_succ,iid,PMF.bind_map]
    change ((μ.bind fun w => (Threshold.seqPMF (List.replicate n μ)).map (w :: ·)).map _) = _
    rw [PMF.map_bind]
    congr 1
    funext w
    simp only [← ih,Function.comp_apply,PMF.map_comp]
    rfl

def emit (packKeys : List Key → Word × Word × Word) (ks : List Key) : Word :=
  let (pk,vk,sk) := packKeys ks
  encodeTuple [pk,vk,sk]

/-- Only the support of honest base key-generation outputs needs packing. -/
def Packs (M Q : Machine) (x : Word) (n : ℕ) (packKeys : List Key → Word × Word × Word) : Prop :=
  ∀ ws ∈ (Threshold.seqPMF (List.replicate n (M.run x))).support,
    Q.run (MultiTapeTM.frame x ++ encodeTuple ws.reverse) =
      PMF.pure (emit packKeys (ws.map readKey))

theorem packed_run (M Q : Machine) (x input : Word) (n : ℕ) (f : List Key → Word × Word × Word)
    (h : Packs M Q x n f) :
    (GenericThresholdSig.KeyLoop.batch M Q x n).run input =
      (iid ((M.run x).map readKey) n).map (emit f) := by
  rw [GenericThresholdSig.KeyLoop.batch_run,← iid_raw,PMF.map_comp,← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  exact h

theorem sig_run (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (Q : Machine) (h : Packs (S.machine Signature.Alg.keyGen) Q (encodeTuple [Signature.paramsWord b])
      p.n GenericThresholdSig.pack) :
    (GenericThresholdSig.KeyLoop.batch (S.machine Signature.Alg.keyGen) Q
      (encodeTuple [Signature.paramsWord b]) p.n).run (encodeTuple [ThresholdSig.paramsWord p]) =
      (iid (Signature.keyGen b S) p.n).map (emit GenericThresholdSig.pack) := by
  have hμ : Signature.keyGen b S = ((S.machine Signature.Alg.keyGen).run
      (encodeTuple [Signature.paramsWord b])).map readKey := by
    simp only [Signature.keyGen,out2,Impl.run,PMF.map_comp]; rfl
  rw [hμ]; exact packed_run _ _ _ _ _ _ h

theorem dec_run (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig)
    (Q : Machine) (h : Packs (E.machine PKE.Alg.keyGen) Q (encodeTuple [PKE.paramsWord b])
      p.n GenericThresholdDec.pack) :
    (GenericThresholdSig.KeyLoop.batch (E.machine PKE.Alg.keyGen) Q
      (encodeTuple [PKE.paramsWord b]) p.n).run (encodeTuple [ThresholdDec.paramsWord p]) =
      (iid (PKE.keyGen b E) p.n).map (emit GenericThresholdDec.pack) := by
  have hμ : PKE.keyGen b E = ((E.machine PKE.Alg.keyGen).run
      (encodeTuple [PKE.paramsWord b])).map readKey := by
    simp only [PKE.keyGen,out2,Impl.run,PMF.map_comp]; rfl
  rw [hμ]; exact packed_run _ _ _ _ _ _ h

end Foundations.GenericThresholdDec.KeyLoop
