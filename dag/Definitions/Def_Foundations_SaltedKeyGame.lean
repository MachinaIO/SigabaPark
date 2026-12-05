import Definitions.Def_Foundations_SaltedRawSecurity

/-! # Native key generation and verification in the salted signature bound

The base term is Attack Game 13.1 for the actual one-channel tape reducer.
The target client generates the same signature keys privately and plants
the selected query in the native TCR signing transcript. The experiments
use the base public setup word and public key as the adversary input. -/
namespace Foundations.SaltedKeyGame
open SigabaNeo Cslib Cslib.Probability.PMF SaltedTargetRelay SaltedNativeBridge SaltedRawSecurity
open RandomizedDigestSign (input)
open MerkleSlotExtraction (test)

noncomputable def unpack (w : W) := ((decodeTuple 2 w).getD 0 [],(decodeTuple 2 w).getD 1 [])
noncomputable def generate (b : Signature.Params) (s : Impl Signature.sig) : ProbComp (W × W) :=
  let M := s.machine Signature.Alg.keyGen
  unpack <$> M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time (encodeTuple [Signature.paramsWord b])
theorem keyLaw (b : Signature.Params) (s : Impl Signature.sig) : (generate b s).eval=Signature.keyGen b s := by
  simp [generate,Signature.keyGen,out2,Impl.run,Machine.run,ProbComp.eval_map,PMF.map_comp,unpack,Function.comp_def] <;> rfl

theorem pureVerify (b : Signature.Params) (s : Impl Signature.sig) (pk u v : W) :
    ∃ w, Signature.verify b s pk u v = PMF.pure w := by
  obtain ⟨w,hw⟩ := CarterWegmanPoly.run_pure (s.machine Signature.Alg.verify) (s.deterministic _ rfl)
    (encodeTuple [Signature.paramsWord b,pk,u,v])
  exact ⟨_,by rw [Signature.verify,Glue.out1_eq_map s _ rfl,hw,PMF.pure_map]⟩
noncomputable def verdict (b : Signature.Params) (s : Impl Signature.sig) (pk u v : W) :=
  decide (Classical.choose (pureVerify b s pk u v)=[true])

noncomputable def outcome (b : Signature.Params) (s : Impl Signature.sig) (pk : W) (z : W × List (W × W)) : PMF Signature.Outcome :=
  match decodeArgs 2 z.1 with
  | some [m,v] => (Signature.verify b s pk m v).map fun w => (some (m,v),z.2,w)
  | _ => PMF.pure (none,z.2,[])

theorem score (b : Signature.Params) (s : Impl Signature.sig) (pk : W) (μ : PMF (W × List (W × W))) :
    ((μ.map (fun z => (z.1,z.2.map Prod.fst))).map (test (base b (verdict b s pk)))) true ≤
    ((μ.bind (outcome b s pk)).map (test (Signature.Wins b))) true := by
  classical
  rw [PMF.map_comp,← PMF.bind_pure_comp,PMF.map_bind,PMF.bind_apply,PMF.bind_apply]
  apply tsum_le_tsum; intro z;apply mul_le_mul_of_nonneg_left _ (zero_le (a:=μ z))
  by_cases ok : base b (verdict b s pk) (z.1,z.2.map Prod.fst)
  · obtain ⟨m,v,code,legal,fresh,acc⟩ := ok
    have he : decodeArgs 2 z.1=some [m,v] := by rw [code];exact CPACipher.decodeArgs_encodeTuple [m,v]
    have pv := Classical.choose_spec (pureVerify b s pk m v)
    have av : Classical.choose (pureVerify b s pk m v)=[true] := of_decide_eq_true acc
    rw [av] at pv
    have hh : Signature.Wins b (some (m,v),z.2,[true]) := ⟨legal,rfl,fresh⟩
    simp [outcome,he,pv,test,hh] <;> split <;> simp
  · simp [Function.comp_def,test,ok]

def publicWord (b : Signature.Params) (pk : W) := encodeTuple [Signature.paramsWord b,pk]

noncomputable def challenger (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params) (s : Impl Signature.sig)
    (A : Machine 1) (Q : ℕ) [NeZero Q] : ProbOracleComp Ch W := do
  let keys ← ProbOracleComp.sample (generate b s)
  SaltedTargetGame.forger p (fun r m => signer b s keys.2 (input (NativeSaltedSignature.digest p h) r m))
    (pick <$> A.machine.runOracle A.time (publicWord b keys.1)) Q

theorem security (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params) (s : Impl Signature.sig)
    (D : Machine) (B Q : ℕ) [NeZero Q] (hk : p.keyLen≤B) (ht : D.time≤B)
    (eval : ∀ r m,r.length=p.keyLen → TCRHash.IsMsg p m →
      D.run (encodeTuple [m,r])=PMF.pure (NativeSaltedSignature.digest p h r m))
    (domain : ∀ r m,r.length=p.keyLen → TCRHash.IsMsg p m →
      Signature.IsMsg b (input (NativeSaltedSignature.digest p h) r m))
    (A : Machine 1) (hw : A.time≤B) (hq : A.time≤Q) :
    let H := NativeSaltedSignature.digest p h
    let real := (Signature.keyGen b s).bind fun k =>
      (A.runWith (honest p (fun r m => signer b s k.2 (input H r m))) (publicWord b k.1) []).map
        (test (valid p H (verdict b s k.1)))
    let R := SaltedReducerGame.reducer true B p.keyLen D p.msgLens.toList A (s.machine Signature.Alg.sign).time
    real true ≤ ((Signature.forgeExp b s none R).map (test (Signature.Wins b))) true +
      (Q:ENNReal)*(SaltedTargetGame.game p h (challenger p h b s A Q)) true := by
  intro H real R
  let sig := fun (k : W × W) => ((R.runWith (Signature.signOracle b s none k.2) (publicWord b k.1) []).bind
    (outcome b s k.1)).map (test (Signature.Wins b))
  let tcr := fun (k : W × W) => SaltedTargetGame.game p h (SaltedTargetGame.forger p
    (fun r m => signer b s k.2 (input H r m)) (pick <$> A.machine.runOracle A.time (publicWord b k.1)) Q)
  have eqs : (Signature.forgeExp b s none R).map (test (Signature.Wins b)) = (Signature.keyGen b s).bind sig := by
    rw [Signature.forgeExp,PMF.map_bind]; rfl
  have eqt : SaltedTargetGame.game p h (challenger p h b s A Q)=(Signature.keyGen b s).bind tcr := by
    simp only [SaltedTargetGame.game,challenger,ProbOracleComp.runWith_sample_bind,keyLaw,PMF.bind_bind,tcr] <;> rfl
  rw [eqs,eqt]
  unfold real
  simp only [PMF.bind_apply,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
  apply tsum_le_tsum;intro k
  have h₁ := SaltedRawSecurity.security p h b s k.2 D B Q hk ht eval domain (verdict b s k.1) A (publicWord b k.1) hw hq
  have h₂ := score b s k.1 (R.runWith (Signature.signOracle b s none k.2) (publicWord b k.1) [])
  simpa only [mul_add,mul_left_comm (Q:ENNReal),sig,tcr] using
    mul_le_mul_of_nonneg_left (h₁.trans (add_le_add_left h₂ _)) (zero_le (a:=Signature.keyGen b s k))
end Foundations.SaltedKeyGame
