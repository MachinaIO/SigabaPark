import Definitions.Def_Foundations_SigChallengeIDExtractedGame

/-! # Primitive forgery checks for witnesses extracted at game termination

The original verifier is deterministic. Consequently a saved accepting
response still verifies when the primitive experiment reruns verification.
The linkage uses the ordinary message freshness predicate for signatures
and the pair freshness predicate for the MAC.
-/
namespace Foundations.SigChallengeIDPrimitiveWitness
open SigabaNeo Cslib SigChallengeID SigChallengeIDActiveCalls SigChallengeIDExtractedGame SigChallengeIDExtraction

private theorem accepted (M : Machine) (hm : M.Deterministic) (w : W)
    (h : encBit true ∈ (output M w).support) : output M w=PMF.pure [true] := by
  obtain ⟨b,hb⟩ := ElGamalM.run_pure_of_det M hm w
  unfold output at *
  rw [hb,PMF.pure_map] at h ⊢
  exact congrArg PMF.pure ((PMF.mem_support_pure_iff ..).1 h).symm

theorem mac_wins (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (hn : n∈q.msgLens)
    (k : W) (hk : k.length=q.keyLen) (s : State) (valid : Valid p (mac p q J n) n k s)
    (signed : List (W × W)) (log : ∀ r ∈ signed,r.1 ∈ s.1.past) :
    ∃ c z, s.2=some (c,z) ∧ MAC.forgeryWins q J k signed (encodeTuple [c,z])=PMF.pure true := by
  obtain ⟨c,z,eq,len,fresh,acc⟩ := valid
  refine ⟨c,z,eq,?_⟩
  have call := (calls p (MAC.paramsWord q) n q.keyLen (PasswordMoves.draw p q.keyLen)
    (J.machine MAC.Alg.sign) (J.machine MAC.Alg.verify) (J.deterministic _ rfl) k c z hk.le).2
  change ID.verify2 p (mac p q J n) k c z = _ at call
  rw [call] at acc
  split at acc
  next h =>
    have ver := accepted _ (J.deterministic MAC.Alg.verify rfl) _ acc
    have msg : MAC.IsMsg q c := show c.length∈_ by rwa [len]
    have pair : (c,z)∉signed := fun h => fresh (log _ h)
    have parse : decodeArgs 2 (encodeTuple [c,z])=some [c,z] := CPACipher.decodeArgs_encodeTuple [c,z]
    simp only [MAC.forgeryWins,parse,msg,pair,and_self,ite_true,MAC.accepts,MAC.verify,Glue.out1_eq_map J MAC.Alg.verify rfl]
    change (output (J.machine MAC.Alg.verify) _).map _ = _
    rw [ver,PMF.pure_map];rfl
  next => simp [encBit] at acc

theorem sig_wins (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (hn : n∈q.msgLens)
    (vk : W) (hk : vk.length≤(J.machine Signature.Alg.keyGen).time) (s : State)
    (valid : Valid p (signature p q J n) n vk s) (signed : List (W × W))
    (log : ∀ r ∈ signed,r.1 ∈ s.1.past) :
    ∃ c z, s.2=some (c,z) ∧ Signature.verify q J vk c z=PMF.pure [true] ∧
      Signature.Wins q (some (c,z),signed,[true]) := by
  obtain ⟨c,z,eq,len,fresh,acc⟩ := valid
  refine ⟨c,z,eq,?_⟩
  have call := (calls p (Signature.paramsWord q) n (J.machine Signature.Alg.keyGen).time
    ((GlueP.wordMP (encodeTuple [Signature.paramsWord q])).andThenLin (J.machine Signature.Alg.keyGen))
    (J.machine Signature.Alg.sign) (J.machine Signature.Alg.verify) (J.deterministic _ rfl) vk c z hk).2
  change ID.verify2 p (signature p q J n) vk c z = _ at call
  rw [call] at acc
  split at acc
  next h =>
    have ver := accepted _ (J.deterministic Signature.Alg.verify rfl) _ acc
    have msg : Signature.IsMsg q c := show c.length∈_ by rwa [len]
    have newMsg : c ∉ signed.map Prod.fst := by
      intro hm
      obtain ⟨r,hr,eq'⟩ := List.mem_map.mp hm
      exact fresh (eq' ▸ log r hr)
    rw [Signature.verify,Glue.out1_eq_map J Signature.Alg.verify rfl]
    exact ⟨ver,msg,rfl,newMsg⟩
  next => simp [encBit] at acc

end Foundations.SigChallengeIDPrimitiveWitness
