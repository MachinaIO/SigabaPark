import Definitions.Def_Foundations_SigChallengeIDKeyedGames

/-! # Honest correctness of the guarded implementations used by the native reductions -/
namespace Foundations.SigChallengeIDNativeCorrect
open SigabaNeo SigabaNeo.Tape.Prog Cslib SigChallengeID SigChallengeIDActiveCalls
open SigChallengeIDGuard (W)

private theorem first (p : ID.Params) (pw : W) (n B : ℕ) (G S V : Machine) (hv : V.Deterministic)
    (sk : W) : ID.prove1 p (impl p pw n B G S V hv) sk = PMF.pure ([],[]) := by
  change ((GlueP.wordMP _).run _ |>.map _ |>.map _) = _
  rw [GlueP.run_wordMP,PMF.pure_map,PMF.pure_map]
  change PMF.pure (((decodeTuple 2 (encodeTuple [[],[]])).getD 0 []),
    ((decodeTuple 2 (encodeTuple [[],[]])).getD 1 [])) = _
  rw [show 2 = ([[],[]] : List W).length from rfl,decodeTuple_encodeTuple]; rfl


theorem correct (p : ID.Params) (pw : W) (n keys : ℕ) (G S V : Machine) (hv : V.Deterministic)
    (D : PMF (W × W)) (hD : ID.gen p (impl p pw n (cap p pw n keys S.time) G S V hv)=D)
    (sizes : ∀ k ∈ D.support, k.1.length≤keys ∧ k.2.length≤keys)
    (ok : ∀ k ∈ D.support, ∀ c, c.length=n → ∀ z ∈ (output S (encodeTuple [pw,k.2,c])).support,
      ∀ b ∈ (output V (encodeTuple [pw,k.1,c,z])).support, b=encBit true) :
    ID.Correct p (impl p pw n (cap p pw n keys S.time) G S V hv) := by
  intro k hk r hr
  rw [hD] at hk
  obtain ⟨hvlen,hslen⟩ := sizes k hk
  rw [ID.honestRun,first,PMF.pure_bind,fresh,PMF.bind_map] at hr
  obtain ⟨c,hc,h⟩ := (PMF.mem_support_bind_iff ..).mp hr
  have len := BitString.length_of_mem_support_uniformList hc
  obtain ⟨z,hz,hb⟩ := (PMF.mem_support_bind_iff ..).mp h
  dsimp only at hz hb
  rw [(calls p pw n keys G S V hv k.2 c [] hslen).1,if_pos len] at hz
  obtain ⟨b,hdec,rfl⟩ := (PMF.mem_support_map_iff ..).mp hb
  have fit : (encodeTuple [ID.paramsWord p,k.1,c,z]).length≤cap p pw n keys S.time := by
    have hl := output_size _ _ _ hz
    simp [cap,encodeTuple_cons,encodeTuple_nil];omega
  rw [(calls p pw n keys G S V hv k.1 c z hvlen).2,if_pos fit] at hdec
  exact ok k hk c len z hz b hdec

theorem mac (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (hn : n ∈ q.msgLens)
    (hc : MAC.Correct q J) :
    ID.Correct p (SigChallengeIDActiveCalls.mac p q J n) := by
  apply correct p (MAC.paramsWord q) n q.keyLen (PasswordMoves.draw p q.keyLen)
    (J.machine MAC.Alg.sign) (J.machine MAC.Alg.verify) (J.deterministic _ rfl)
    ((uniformWord q.keyLen).map (fun w => (w,w))) (SigChallengeIDKeyedGames.mac_keys p q J n)
  · intro k hk
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hk
    have hl := BitString.length_of_mem_support_uniformList hw
    exact ⟨hl.le,hl.le⟩
  intro k hk
  obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hk
  have hlen := BitString.length_of_mem_support_uniformList hw
  intro c hcl z hz b hb
  have hmac := hc w c hlen (show MAC.IsMsg q c from (show c.length ∈ q.msgLens by rwa [hcl]))
  have hS : z ∈ (MAC.sign q J w c).support := by
    rw [MAC.sign,Glue.out1_eq_map _ _ rfl]; exact hz
  have hV : b ∈ (MAC.verify q J w c z).support := by
    rw [MAC.verify,Glue.out1_eq_map _ _ rfl]; exact hb
  have hm : MAC.Accepts b ∈ (MAC.honestLaw q J w c).support :=
    (PMF.mem_support_bind_iff ..).2 ⟨z,hS,(PMF.mem_support_map_iff ..).2 ⟨b,hV,rfl⟩⟩
  rw [(PMF.apply_eq_one_iff ..).mp hmac] at hm
  simpa [MAC.Accepts,encBit] using hm

theorem signature (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (hn : n ∈ q.msgLens) (hc : Signature.Correct q J) :
    ID.Correct p (SigChallengeIDActiveCalls.signature p q J n) := by
  apply correct p (Signature.paramsWord q) n (J.machine Signature.Alg.keyGen).time
    ((GlueP.wordMP (encodeTuple [Signature.paramsWord q])).andThenLin (J.machine Signature.Alg.keyGen))
    (J.machine Signature.Alg.sign) (J.machine Signature.Alg.verify) (J.deterministic _ rfl)
    (Signature.keyGen q J) (SigChallengeIDKeyedGames.sig_keys p q J n) (sig_sizes q J)
  intro k hk
  intro c hcl z hz b hb
  have hc' := hc k hk c (show Signature.IsMsg q c from (show c.length ∈ q.msgLens by rwa [hcl]))
  have hS : z ∈ (Signature.sign q J k.2 c).support := by
    rw [Signature.sign,Glue.out1_eq_map _ _ rfl]; exact hz
  have hV : b ∈ (Signature.verify q J k.1 c z).support := by
    rw [Signature.verify,Glue.out1_eq_map _ _ rfl]; exact hb
  have hm : b ∈ (Signature.verifyLaw q J k.1 k.2 c).support :=
    (PMF.mem_support_bind_iff ..).2 ⟨z,hS,hV⟩
  rwa [(PMF.apply_eq_one_iff ..).mp hc', Set.mem_singleton_iff] at hm

end Foundations.SigChallengeIDNativeCorrect
