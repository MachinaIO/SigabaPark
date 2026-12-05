import Definitions.Def_Foundations_MaskedNonceCBC

open Foundations SigabaNeo Cslib Foundations.MaskedNonceCBC

theorem solution (p : NonceCipher.Params) (q : BlockCipher.Params) (F : PRF.Params)
    (E : Impl BlockCipher.sig) (hn : F.inLen=p.nonceLen) (ho : F.outLen=q.blockLen) (b : Bool) (A : Machine 1) :
    ProbOracleComp.IsQueryBounded (program p q E b A) A.time ∧
    (∀ mask, mask.bind (fun f => (ProbOracleComp.runWith (PRF.evalOracle p.nonceLen f) (program p q E b A) ()).map Prod.fst) =
      game p q E mask b A) ∧ game p q E (PRF.idealFun F) b A = (uniformWord q.keyLen).bind (fun k =>
        A.runWith (FreshNonceHybrid.handler (NonceCounterSchedule.Game.parse p b) (fun _ m =>
          (CBC.encLaw q.blockLen (BlockCipher.enc q E k) m).map (List.drop q.blockLen))) (NonceCipher.paramsWord p) []) := by
  exact ⟨calls_bound ..,fun mask => program_game p q E mask b A,ideal p q F E hn ho b A⟩
