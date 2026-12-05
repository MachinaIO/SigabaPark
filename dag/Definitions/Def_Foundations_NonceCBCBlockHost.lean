import Definitions.Def_Foundations_NonceCBCStrip
import Definitions.Def_Foundations_NonceCBCMaskHost
import Definitions.Def_Foundations_CBC_RedFinal

namespace Foundations.NonceCBCBlockHost
open SigabaNeo Cslib Probability.PMF NonceSealTape NonceChallengeHost CBC

noncomputable def adapter (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (n L : ℕ) (A : Machine 1) :=
  NonceCBCStrip.machine n ((L+1)*n) (machine p E J ((L+1)*n) false false A)

theorem endpoint (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (n L : ℕ)
    (A : Machine 1) (b : Bool) (ans : W → PMF W) (he : p.msgLens=E.msgLens)
    (hlen : ∀ m,Cipher.IsMsg E m → ∀ w∈(ans m).support,w.length≤(L+1)*n) (x : W) :
    (adapter p E J n L A).runWith (CPACipher.cpaOracle E ans b) x () =
      (A.runWith (FreshNonceHybrid.handler (NonceCounterSchedule.Game.parse p b)
        (fun _ m => (ans m).map (List.drop n))) (NonceCipher.paramsWord p) []).map (fun z => (z.1,())) := by
  rw [adapter,NonceCBCStrip.run]
  · apply observed
    apply NonceChallengeExperiment.step
    intro l r iv hl eq hv us
    have h₁ : Cipher.IsMsg E l := by change l.length∈E.msgLens;rw [←he];exact hl
    have h₂ : Cipher.IsMsg E r := by change r.length∈E.msgLens;rw [←eq];exact h₁
    have hm : Cipher.IsMsg E (if b then r else l) := by cases b <;> assumption
    simp only [Bool.false_eq_true,ite_false,NonceCBCStrip.oracle,CPACipher.cpaOracle,
      CPACipher.lorPair_encodeTuple E b l r h₁ h₂ eq,NonceChallengeExchange.answer,PMF.pure_map,
      PMF.bind_map,PMF.map_comp,Function.comp_def,PMF.bind_pure_comp]
    apply Probability.PMF.map_congr_on_support
    intro c hc
    have h := hlen _ hm _ hc
    simp [NonceChallengeReply.publish,List.take_of_length_le (by simp;omega : (c.drop n).length≤(L+1)*n)]
  · intro q u r hr
    cases h : CPACipher.lorPair E b q.2 with
    | none =>
      obtain rfl : r=([],u) := by simpa [CPACipher.cpaOracle,h] using hr
      simp
    | some m =>
      simp only [CPACipher.cpaOracle,h] at hr
      obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact hlen m (CTR.isMsg_of_lorPair h) _ hw

theorem length (E : Cipher.Params) (n L : ℕ) (g : W → PMF W) (hg : PRFMAC.DetFun n n g)
    (ml : ∀ m,Cipher.IsMsg E m → CTR.blocks n m≤L)
    (md : ∀ m,Cipher.IsMsg E m → CTR.blocks n m*n=m.length) (m : W) (hm : Cipher.IsMsg E m)
    (w : W) (hw : w∈(encLaw n g m).support) : w.length≤(L+1)*n := by
  obtain ⟨iv,hi,c,hh,rfl⟩ := (by simpa only [encLaw,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] using hw :
    ∃ iv∈(uniformWord n).support,∃ c∈(chainW g iv (chunks n (CTR.blocks n m) m)).support,iv++c=w)
  have h := CBCR.length_of_mem_chainW n g hg _ iv (length_of_mem_chunks n _ m (md m hm).le) c hh
  rw [List.length_append,BitString.length_of_mem_support_uniformList hi,h,length_chunks,Nat.add_mul]
  have := Nat.mul_le_mul_right n (ml m hm)
  omega

theorem program_eq (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (n L : ℕ)
    (A : Machine 1) (b : Bool) (ans : W → PMF W) (he : p.msgLens=E.msgLens)
    (hlen : ∀ m,Cipher.IsMsg E m → ∀ w∈(ans m).support,w.length≤(L+1)*n) (x : W) :
    ((adapter p E J n L A).runWith (CPACipher.cpaOracle E ans b) x ()).map Prod.fst =
      (ProbOracleComp.runWith (CPACipher.cpaOracle E ans b) (NoncePairReduction.program p n A) ()).map Prod.fst := by
  rw [endpoint p E J n L A b ans he hlen,NoncePairReduction.program,ProbOracleComp.runWith_map,Machine.runWith,
    ←NoncePairReduction.sim p E he b n ans,PMF.map_comp,PMF.map_comp,PMF.map_comp]
  rfl

noncomputable def challenger (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (n L : ℕ) (b : Bool) (A : Machine 1) :=
  CBCR.machB E b n L (adapter p E J n L A)

theorem real (p : NonceCipher.Params) (E : Cipher.Params) (q : BlockCipher.Params) (F : PRF.Params)
    (L : ℕ) (B : Impl BlockCipher.sig) (hc : BlockCipher.Correct q B) (hi : F.inLen=p.nonceLen)
    (ho : F.outLen=q.blockLen) (hk : E.keyLen=q.keyLen) (he : p.msgLens=E.msgLens)
    (ml : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m≤L)
    (md : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m*q.blockLen=m.length)
    (b : Bool) (A : Machine 1) :
    let J := CBCChain.impl E q L B
    outputsOne (MaskedNonceCBC.game p q B (PRF.idealFun F) b A) =
      outputsOne (BlockCipher.bcExp q (BlockCipher.realPerm q B) (challenger p E J q.blockLen L b A)) := by
  intro J
  let D := adapter p E J q.blockLen L A
  have hJ := CBCChain.law E q L B hc hk ml md
  change _ = outputsOne (BlockCipher.bcExp q (BlockCipher.realPerm q B) (CBCR.machB E b q.blockLen L D))
  rw [←CBC.outputsOne_real E q B J hJ hc hk D b _ (CBCR.reductionLaw_machB E b _ L q rfl ml md D)]
  rw [MaskedNonceCBC.ideal _ _ _ _ hi ho]
  have e : CPACipher.cpaExp E (Cipher.enc E J) b D =
      ((uniformWord q.keyLen).bind (fun k => A.runWith (FreshNonceHybrid.handler (NonceCounterSchedule.Game.parse p b)
        (fun _ m => (encLaw q.blockLen (BlockCipher.enc q B k) m).map (List.drop q.blockLen))) (NonceCipher.paramsWord p) [])).map
        (fun z => (z.1,())) := by
    unfold CPACipher.cpaExp
    rw [hk,PMF.map_bind]
    apply bind_congr_on_support
    intro k h
    have hK := BitString.length_of_mem_support_uniformList h
    have eq : CPACipher.cpaOracle E (Cipher.enc E J k) b=CPACipher.cpaOracle E (encLaw q.blockLen (BlockCipher.enc q B k)) b := by
      funext q' u
      unfold CPACipher.cpaOracle
      split
      · rename_i m hm; rw [(hJ k (hK.trans hk.symm)).1 m (CTR.isMsg_of_lorPair hm)]
      · rfl
    rw [eq]
    exact endpoint _ _ _ _ _ _ _ _ he (length E _ L _ (CBC.detFun_enc q B hc k hK) ml md) _
  rw [e];exact (NonceChallengeSecurity.erase _ (fun _ => ())).symm

end Foundations.NonceCBCBlockHost
