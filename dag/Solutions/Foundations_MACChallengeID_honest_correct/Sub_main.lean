import Definitions.Def_Foundations_SigChallengeIDLaws

open Foundations SigabaNeo Cslib Foundations.SigChallengeID
open SigabaNeo.Tape.Prog
set_option maxRecDepth 2048

theorem solution
    (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (hn : n ∈ q.msgLens)
    (hc : MAC.Correct q J) :
    let N := limit p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
    ID.Correct p (symmetric p q J n N) := by
  intro N
  apply correct_from_auth p (MAC.paramsWord q) n q.keyLen (PasswordMoves.draw p q.keyLen)
    (J.machine MAC.Alg.sign) (J.machine MAC.Alg.verify) (J.deterministic _ rfl)
    ((uniformWord q.keyLen).map (fun w => (w,w))) (mac_gen p q J n N)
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
