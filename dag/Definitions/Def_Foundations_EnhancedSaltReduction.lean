import Definitions.Def_Foundations_SaltCollisionSecurity
import Definitions.Def_Foundations_EnhancedSaltOutput

/-! # Enhanced target-collision security against raw tape machines

The enhanced challenger parses the terminal pair as a replacement key and
message. Both the external challenge key and the submitted key participate in
the native hash tests. The compiler uses the same bounded countdown for every
positive signing-query bound. -/
set_option maxRecDepth 4096
namespace Foundations.EnhancedSaltReduction
open SigabaNeo Cslib Cslib.Probability.PMF SaltedTargetRelay SaltCollisionDriver
open SaltCollisionTranscript (Evaluates)
open SaltCollisionReduction (closed oracleLength)
open SaltedNativeBridge (signer)
open SaltedKeyGame (publicWord verdict)
open EnhancedSaltRaw (valid)
open MerkleSlotExtraction (test)

noncomputable def decode (w : W) := (SaltCollisionOutput.field true w,SaltCollisionOutput.field false w)
theorem decodePair (r m : W) : decode (encodeTuple [r,m])=(r,m) := by
  have h : decodeTuple 2 (encodeTuple [r,m])=[r,m] := decodeTuple_encodeTuple [r,m]
  simp [decode,SaltCollisionOutput.field,h]

noncomputable def exp (p : TCRHash.Params) (h : Impl TCRHash.sig) (B : Machine 1) :=
  EnhancedSaltTarget.game p h (decode <$> B.machine.runOracle B.time (TCRHash.paramsWord p))

noncomputable def output (A : Machine 1) := EnhancedSaltOutput.machine A.time
noncomputable def reducer (g : Setup) (A : Machine 1) (j : ℕ) (x : W) :=
  let M := closed g A j x
  let F := output A
  NonceTerminalMachine.machine M (NonceTerminalRoutines.core M F).time g.p.keyLen F

theorem raw (g : Setup) (H : W → W → W) (eval : Evaluates g H) (A : Machine 1) (j : ℕ)
    (ht : A.time≤g.T) (hj : j<g.slots) (x y : W) :
    (reducer g A j x).runWith (TCRHash.tcrOracle g.p) y none =
      (A.runWith (honest g.p (SaltCollisionTranscript.sign g H)) x []).map
        fun z => (encodeTuple [(SaltedRawSecurity.pick z.1).2.1,(SaltedRawSecurity.pick z.1).1],z.2[j]?) := by
  exact SaltCollisionReduction.finalRun g H eval A j ht hj x y (output A)
    (fun w => encodeTuple [(SaltedRawSecurity.pick w).2.1,(SaltedRawSecurity.pick w).1])
    (EnhancedSaltOutput.law A.time)

noncomputable def setup (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params)
    (s : Impl Signature.sig) (sk : W) (A : Machine 1) (Q : ℕ) : Setup :=
  setupOf ⟨p,b,s,false,SaltedNativeSecurity.hashM p h,sk,Q,A.time⟩

theorem evaluates (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params)
    (s : Impl Signature.sig) (sk : W) (A : Machine 1) (Q : ℕ) :
    Evaluates (setup p h b s sk A Q) (NativeSaltedSignature.digest p h) := by
  intro r m hr hm
  change r.length=p.keyLen at hr
  change TCRHash.IsMsg p m at hm
  exact (NativeSaltedSignature.evaluate p h (SaltedNativeSecurity.bound p) m r (by unfold SaltedNativeSecurity.bound;omega)
    (by have := EtMR.le_maxL p.msgLens hm;unfold SaltedNativeSecurity.bound;omega)
    (by unfold SaltedNativeSecurity.bound;omega)).trans (Classical.choose_spec (NativeSaltedSignature.pointMass p h r m))

noncomputable def attack (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params)
    (s : Impl Signature.sig) (k : W × W) (A : Machine 1) (Q j : ℕ) :=
  reducer (setup p h b s k.2 A Q) A j (SaltedKeyGame.publicWord b k.1)

theorem averaged (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params)
    (s : Impl Signature.sig) (A : Machine 1) (Q : ℕ) [NeZero Q] :
    EnhancedSaltTarget.game p h (EnhancedSaltKeys.challenger p h b s A Q) =
      (Signature.keyGen b s).bind fun k => (uniformOfFintype (Fin Q)).bind
        fun j => exp p h (attack p h b s k A Q j.val) := by
  unfold EnhancedSaltTarget.game EnhancedSaltKeys.challenger EnhancedSaltTarget.forger
  simp only [ProbOracleComp.runWith_sample_bind,SaltedKeyGame.keyLaw,ProbComp.eval_uniform,PMF.bind_bind]
  apply congrArg (PMF.bind (Signature.keyGen b s));funext k
  apply congrArg (PMF.bind (uniformOfFintype (Fin Q)));funext j
  let g := setup p h b s k.2 A Q
  let H := NativeSaltedSignature.digest p h
  let x := SaltedKeyGame.publicWord b k.1
  let S := SaltCollisionTranscript.sign g H
  have eq := simulation p j.val S (SaltedRawSecurity.pick <$> A.machine.runOracle A.time x) []
  simp only [List.length_nil,List.getElem?_nil,ProbOracleComp.runWith_map,PMF.map_comp] at eq
  rw [exp,EnhancedSaltTarget.game,ProbOracleComp.runWith_map]
  change _ = (((attack p h b s k A Q j.val).runWith (TCRHash.tcrOracle p) (TCRHash.paramsWord p) none).map (Prod.map decode id)).bind _
  rw [show (attack p h b s k A Q j.val).runWith (TCRHash.tcrOracle p) (TCRHash.paramsWord p) none = _ from
    raw g H (evaluates p h b s k.2 A Q) A j.val le_rfl j.isLt x (TCRHash.paramsWord p),PMF.bind_map]
  simp only [ProbOracleComp.runWith_bind,PMF.bind_bind,ProbOracleComp.runWith_pure,PMF.pure_bind]
  change (ProbOracleComp.runWith _ (relay p j.val S _ 0) none).bind _ = _
  rw [eq,PMF.bind_map,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext z
  simp only [Function.comp_apply,Prod.map,id_eq,decodePair]

theorem security (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params) (s : Impl Signature.sig)
    (hw : TCRHash.WellDefined p h) (hm : p.digestLen∈b.msgLens) (A : Machine 1)
    (Q : ℕ) [NeZero Q] (hq : ∀ k∈(Signature.keyGen b s).support, ∀ z∈(A.runWith (honest p (fun r m => signer b s k.2 (NativeSaltedSignature.digest p h r m))) (publicWord b k.1) []).support, z.2.length≤Q) :
    ∃ k∈(Signature.keyGen b s).support, ∃ j : Fin Q,
      let H := NativeSaltedSignature.digest p h
      let real := (Signature.keyGen b s).bind fun z =>
        (A.runWith (honest p (fun r m => signer b s z.2 (H r m))) (publicWord b z.1) []).map
          (test (valid p H (verdict b s z.1)))
      real true ≤ ((Signature.forgeExp b s none (EnhancedSaltNative.reducer p h s A)).map (test (Signature.Wins b))) true +
        (Q:ENNReal)*(exp p h (attack p h b s k A Q j.val)) true := by
  have bnd := EnhancedSaltNative.securityQueries p h b s hw hm A Q hq
  rw [averaged] at bnd
  let n := (s.machine Signature.Alg.keyGen).time
  have fin : (Signature.keyGen b s).support.Finite :=
    ((List.finite_length_le Bool n).prod (List.finite_length_le Bool n)).subset
      (fun k hk => SigChallengeID.sig_sizes b s k hk)
  obtain ⟨k,hk,ok⟩ := SaltCollisionSecurity.select (Signature.keyGen b s) fin (fun k =>
    (uniformOfFintype (Fin Q)).bind (fun j => exp p h (attack p h b s k A Q j.val)))
  obtain ⟨j,_,best⟩ := SaltCollisionSecurity.select (uniformOfFintype (Fin Q)) (Set.toFinite _) (fun j =>
    exp p h (attack p h b s k A Q j.val))
  exact ⟨k,hk,j,bnd.trans (add_le_add_right (mul_le_mul_of_nonneg_left (ok.trans best) zero_le) _)⟩

end Foundations.EnhancedSaltReduction
