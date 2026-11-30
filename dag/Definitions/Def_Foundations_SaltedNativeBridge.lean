import Definitions.Def_Foundations_SaltedAdaptiveSecurity

/-! # Joint raw signature-reducer law on a native salted signing transcript

The base signing host records payload/signature pairs. Projecting its messages
from the compiled reducer gives precisely the salted payloads of the honest
native experiment, with the final raw candidate passed through the extractor. -/
namespace Foundations.SaltedNativeBridge
open SigabaNeo Cslib Cslib.Probability.PMF SaltedTargetRelay
open RandomizedDigestSign (input)
open SaltedAdaptiveSecurity (messages)
noncomputable def signer (p : Signature.Params) (s : Impl Signature.sig) (sk m : W) : ProbComp W :=
  let M := s.machine Signature.Alg.sign
  StreamCipher.dec1 <$> M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time
    (encodeTuple [Signature.paramsWord p,sk,m])
theorem signerLaw (p : Signature.Params) (s : Impl Signature.sig) (sk m : W) :
    (signer p s sk m).eval=Signature.sign p s sk m := by
  rw [Signature.sign,Glue.out1_eq_map s Signature.Alg.sign rfl]
  simp [signer,Machine.run,ProbComp.eval_map]

noncomputable def flat (p : TCRHash.Params) (H : W → W → W) (S : W → ProbComp W)
    (q : Fin 1 × W) (l : List W) := if TCRHash.IsMsg p q.2 then
    (uniformWord p.keyLen).bind fun r => (S (input H r q.2)).eval.map
      fun v => (encodeTuple [v,r],l++[input H r q.2]) else PMF.pure ([],l)

theorem source (p : TCRHash.Params) (H : W → W → W) (S : W → ProbComp W) (A : Machine 1) (x : W) :
    (A.runWith (honest p (fun r m => S (input H r m))) x []).map (fun z => (z.1,messages H z.2)) =
      A.runWith (flat p H S) x [] := by
  apply ProbOracleComp.runWith_map_state _ _ (messages H)
  intro q l
  by_cases ok : TCRHash.IsMsg p q.2
  · simp only [honest,flat,ok,ite_true,PMF.map_bind,PMF.map_comp]
    simp [messages,Function.comp_def]
  · simp [honest,flat,ok]

theorem actual (p : TCRHash.Params) (b : Signature.Params) (s : Impl Signature.sig) (sk : W)
    (D : Machine) (H : W → W → W) (eval : ∀ r m, r.length=p.keyLen → TCRHash.IsMsg p m →
      D.run (encodeTuple [m,r])=PMF.pure (H r m))
    (domain : ∀ r m,r.length=p.keyLen → TCRHash.IsMsg p m → Signature.IsMsg b (input H r m))
    (A : Machine 1) (x : W) :
    (A.runWith (SaltedSigningRelay.oracle b s sk true p.keyLen D p.msgLens.toList) x []).map
        (fun z => (z.1,z.2.map Prod.fst)) = A.runWith (flat p H (signer b s sk)) x [] := by
  apply ProbOracleComp.runWith_map_state _ _ (List.map Prod.fst)
  intro q l
  have guard : q.2.length∈p.msgLens.toList ↔ TCRHash.IsMsg p q.2 := by simp [TCRHash.IsMsg,HasLen]
  by_cases ok : TCRHash.IsMsg p q.2
  · simp only [SaltedSigningRelay.oracle,guard,ok,ite_true,flat,SaltedSigningRelay.draws,PMF.bind_bind,PMF.map_bind]
    apply bind_congr_on_support;intro r hr
    have len := BitString.length_of_mem_support_uniformList hr
    have legal : Signature.IsMsg b (encodeTuple [r,H r q.2]) := domain r q.2 len ok
    simp [eval r q.2 len ok,SaltedSignatureTape.payload,Signature.signOracle,legal,
      RandomizedDigestSign.input,signerLaw,PMF.map_comp,Function.comp_def]
  · simp [SaltedSigningRelay.oracle,guard,flat,ok]

theorem run (p : TCRHash.Params) (b : Signature.Params) (s : Impl Signature.sig) (sk : W)
    (D : Machine) (H : W → W → W) (eval : ∀ r m, r.length=p.keyLen → TCRHash.IsMsg p m →
      D.run (encodeTuple [m,r])=PMF.pure (H r m))
    (domain : ∀ r m,r.length=p.keyLen → TCRHash.IsMsg p m → Signature.IsMsg b (input H r m))
    (B : ℕ) (hk : p.keyLen≤B) (ht : D.time≤B) (A : Machine 1) (x : W) :
    let R := SaltedReducerGame.reducer true B p.keyLen D p.msgLens.toList A (s.machine Signature.Alg.sign).time
    ((R.runWith (Signature.signOracle b s none sk) x []).map (fun z => (z.1,z.2.map Prod.fst))) =
    (A.runWith (honest p (fun r m => signer b s sk (input H r m))) x []).bind fun z =>
      ((SaltedForgeryTape.extract true B D).run z.1).map fun v => (v,messages H z.2) := by
  intro R
  let F := fun (z : W × List W) => ((SaltedForgeryTape.extract true B D).run z.1).map (fun v => (v,z.2))
  have eq := (actual p b s sk D H eval domain A x).trans (source p H (signer b s sk) A x).symm
  have h := congrArg (fun μ => PMF.bind μ F) eq
  simp only [PMF.bind_map,Function.comp_def] at h
  rw [show R.runWith _ x [] = _ from SaltedReducerGame.game b s sk true B p.keyLen D p.msgLens.toList A hk ht x [],PMF.map_bind]
  simpa only [F,Function.comp_def,PMF.map_comp] using h

end Foundations.SaltedNativeBridge
