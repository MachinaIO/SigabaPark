import Definitions.Def_Foundations_NonceChallengeExperiment
import Definitions.Def_Foundations_MultiKeyFixedGame

namespace Foundations.NonceChallengeHost
open SigabaNeo Cslib Turing Probability.PMF NonceSealTape NonceChallengeWire NonceChallengeExchange NonceChallengeExperiment
open NonceDerivedCipher (params nonce)

noncomputable def machine (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig)
    (R : ℕ) (key side : Bool) (A : Machine 1) :=
  (NonceChallengeAdaptive.machine p E J R key side A).fixInput (NonceCipher.paramsWord p)

noncomputable def budget (p : NonceCipher.Params) (E : Cipher.Params) (T R e a : ℕ) :=
  fixFactor (NonceCipher.paramsWord p).length *
    (CSM.RedJointCost.factorFor 1 1 * (NonceChallengeAdaptive.workload p E T R e)^20 * a)

theorem cost (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig)
    (R : ℕ) (key side : Bool) (A : Machine 1) :
    (machine p E J R key side A).cost≤budget p E A.time R (J.machine Cipher.Alg.enc).cost A.cost :=
  (Machine.cost_fixInput_le ..).trans (Nat.mul_le_mul_left _ (NonceChallengeAdaptive.cost ..))

theorem observed (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig)
    (R : ℕ) (key side b : Bool) (A : Machine 1) (O : Fin 1 × W → StateT Unit PMF W)
    (ans : Idx p → W → PMF W) (x : W)
    (hstep : ∀ q us, (capped p A.time b ans q us).map (fun z => (z.1,liftState p z.2)) =
      joint p E J A.time R key side O q (liftState p us)) :
    (machine p E J R key side A).runWith O x () =
      (A.runWith (FreshNonceHybrid.handler (NonceCounterSchedule.Game.parse p b) ans)
        (NonceCipher.paramsWord p) []).map (fun z => (z.1,())) := by
  rw [machine,Machine.runWith_fixInput,NonceChallengeAdaptive.run,exact_cap]
  have eq := ProbOracleComp.runWith_map_state _ _ (liftState p) hstep
    (A.machine.runOracle A.time (NonceCipher.paramsWord p)) []
  change _ = A.runWith _ _ ([],()) at eq
  rw [←eq,PMF.map_comp]
  rfl

theorem prf (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (A : Machine 1)
    (b : Bool) (law : PMF (W → PMF W))
    (hf : ∀ f∈law.support,∀ z,z.length=F.inLen → ∀ k∈(f z).support,k.length≤F.outLen) :
    PRF.prfExp F law (machine (params s F E) E J F.outLen true b A) =
      (NonceDerivedCipher.hybrid s F E J law b A).map (fun z => (z.1,())) := by
  unfold PRF.prfExp NonceDerivedCipher.hybrid
  rw [PMF.map_bind]
  apply bind_congr_on_support
  intro f h
  apply observed
  apply step
  intro l r iv hl eq hv us
  dsimp only
  have n := NonceDerivedCipher.nonce_index F.inLen iv hv
  change iv.length=F.inLen at hv
  simp only [answer,ite_true,PRF.evalOracle,hv,PMF.bind_map,Function.comp_def,PMF.map_comp,n,PMF.map_bind]
  change (f iv).bind _ = (f (nonce F.inLen ((BitString.equivFin F.inLen) (PRF.wordFun F.inLen iv)))).bind _
  rw [n]
  apply bind_congr_on_support
  intro k hk
  simp [NonceChallengeReply.publish,List.take_of_length_le (hf f h iv hv k hk),Function.comp_def]

theorem pair (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (A : Machine 1) (b : Bool) :
    MultiKeyFixedGame.multi E J (machine (params s F E) E J (J.machine Cipher.Alg.enc).time false false A) b =
      (A.runWith (FreshNonceHybrid.handler (NonceCounterSchedule.Game.parse (params s F E) b)
        (fun _ m => Cipher.cipherLaw E J m)) (NonceCipher.paramsWord (params s F E)) []).map (fun z => (z.1,())) := by
  apply observed
  apply step
  intro l r iv hl eq hv us
  have h₁ : Cipher.IsMsg E l := hl
  have h₂ : Cipher.IsMsg E r := by change r.length ∈ E.msgLens; rw [←eq];exact h₁
  simp only [Bool.false_eq_true,ite_false,CPACipher.cpaOracle,CPACipher.lorPair_encodeTuple E b l r h₁ h₂ eq,
    answer,PMF.pure_map,PMF.bind_map,Function.comp_def,PMF.bind_pure_comp]
  apply Probability.PMF.map_congr_on_support
  intro c hc
  simp [NonceChallengeReply.publish,List.take_of_length_le (MultiKeyFixedGame.cipher_len _ _ _ _ hc)]

end Foundations.NonceChallengeHost
