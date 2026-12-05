import Definitions.Def_Foundations_SaltCollisionTranscript
import Definitions.Def_Foundations_SaltCollisionOutput
import Definitions.Def_Foundations_NonceTerminalCost

/-! # Compiled fixed-slot reduction to native target collision resistance

The ordinary adversary simulates the signing oracle, fixes the original
forger's public input, and decodes its output into the candidate message for
Attack Game 8.5. The joint law includes the target and challenge salt. -/
namespace Foundations.SaltCollisionReduction
open SigabaNeo Cslib Cslib.Probability.PMF SaltedTargetRelay SaltCollisionDriver
open SaltCollisionTranscript (Evaluates)
open MerkleSlotExtraction (test)

noncomputable def output (A : Machine 1) := TDFExchange.router (SaltCollisionOutput.route A.time true).block
noncomputable def closed (g : Setup) (A : Machine 1) (j : ℕ) (x : W) := (machine g A j).fixInput x
noncomputable def reducer (g : Setup) (A : Machine 1) (j : ℕ) (x : W) :=
  let M := closed g A j x
  let F := output A
  NonceTerminalMachine.machine M (NonceTerminalRoutines.core M F).time g.p.keyLen F

theorem oracleLength (p : TCRHash.Params) (m : W) (s : Option (W × W)) (z : W × Option (W × W))
    (hz : z∈(TCRHash.tcrOracle p (0,m) s).support) : z.1.length≤p.keyLen := by
  cases s with
  | some a => obtain rfl : z=([],some a) := by simpa [TCRHash.tcrOracle] using hz
              exact Nat.zero_le _
  | none =>
    by_cases h : TCRHash.IsMsg p m
    · simp only [TCRHash.tcrOracle,h,ite_true,PMF.mem_support_map_iff] at hz
      obtain ⟨r,hr,rfl⟩ := hz
      exact (BitString.length_of_mem_support_uniformList hr).le
    · obtain rfl : z=([],none) := by simpa [TCRHash.tcrOracle,h] using hz
      exact Nat.zero_le _

theorem finalRun (g : Setup) (H : W → W → W) (eval : Evaluates g H) (A : Machine 1) (j : ℕ)
    (ht : A.time≤g.T) (hj : j<g.slots) (x y : W) (F : Machine) (read : W → W)
    (hf : ∀ w, w.length≤A.time → F.run w=PMF.pure (read w)) :
    (NonceTerminalMachine.machine (closed g A j x) (NonceTerminalRoutines.core (closed g A j x) F).time g.p.keyLen F).runWith (TCRHash.tcrOracle g.p) y none =
      (A.runWith (honest g.p (SaltCollisionTranscript.sign g H)) x []).map fun z => (read z.1,z.2[j]?) := by
  rw [NonceTerminalMachine.run _ _ _ _ le_rfl _ (oracleLength _) _ _,closed,Machine.runWith_fixInput,
    SaltCollisionTranscript.run g H eval A j ht hj,PMF.bind_map,← PMF.bind_pure_comp]
  apply bind_congr_on_support
  intro z hz
  simp only [Function.comp_apply]
  rw [hf z.1 (StreamCipher.length_output_le A _ x [] z hz),PMF.pure_map]

theorem raw (g : Setup) (H : W → W → W) (eval : Evaluates g H) (A : Machine 1) (j : ℕ)
    (ht : A.time≤g.T) (hj : j<g.slots) (x y : W) :
    (reducer g A j x).runWith (TCRHash.tcrOracle g.p) y none =
      (A.runWith (honest g.p (SaltCollisionTranscript.sign g H)) x []).map
        fun z => ((SaltedRawSecurity.pick z.1).1,z.2[j]?) := by
  rw [reducer,NonceTerminalMachine.run _ _ _ _ le_rfl _ (oracleLength _) _ _,closed,Machine.runWith_fixInput,
    SaltCollisionTranscript.run g H eval A j ht hj,PMF.bind_map,← PMF.bind_pure_comp]
  apply bind_congr_on_support
  intro z hz
  simp only [Function.comp_apply]
  have len := StreamCipher.length_output_le A _ x [] z hz
  rw [show (output A).run z.1=_ from SaltCollisionOutput.law A.time true z.1 len,PMF.pure_map]
  rfl

noncomputable def setup (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params)
    (s : Impl Signature.sig) (sk : W) (A : Machine 1) (Q : ℕ) : Setup :=
  setupOf ⟨p,b,s,true,SaltedNativeSecurity.hashM p h,sk,Q,A.time⟩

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
    SaltedTargetGame.game p h (SaltedKeyGame.challenger p h b s A Q) =
      (Signature.keyGen b s).bind fun k => (uniformOfFintype (Fin Q)).bind
        fun j => TCRHash.tcrExp p h (attack p h b s k A Q j.val) := by
  unfold SaltedTargetGame.game SaltedKeyGame.challenger SaltedTargetGame.forger
  simp only [ProbOracleComp.runWith_sample_bind,SaltedKeyGame.keyLaw,ProbComp.eval_uniform,PMF.bind_bind]
  apply congrArg (PMF.bind (Signature.keyGen b s));funext k
  apply congrArg (PMF.bind (uniformOfFintype (Fin Q)));funext j
  let g := setup p h b s k.2 A Q
  let H := NativeSaltedSignature.digest p h
  let x := SaltedKeyGame.publicWord b k.1
  let S := SaltCollisionTranscript.sign g H
  have eq := simulation p j.val S (SaltedRawSecurity.pick <$> A.machine.runOracle A.time x) []
  simp only [List.length_nil,List.getElem?_nil,ProbOracleComp.runWith_map,PMF.map_comp] at eq
  rw [TCRHash.tcrExp,show (attack p h b s k A Q j.val).runWith (TCRHash.tcrOracle p) (TCRHash.paramsWord p) none = _ from
    raw g H (evaluates p h b s k.2 A Q) A j.val le_rfl j.isLt x (TCRHash.paramsWord p),PMF.bind_map]
  simp only [ProbOracleComp.runWith_bind,PMF.bind_bind,ProbOracleComp.runWith_pure,PMF.pure_bind]
  change (ProbOracleComp.runWith _ (relay p j.val S _ 0) none).bind _ = _
  rw [eq,PMF.bind_map]
  rfl

end Foundations.SaltCollisionReduction
