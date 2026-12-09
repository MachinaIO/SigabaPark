import Definitions.Def_Foundations_MACChallengeIDVerificationPort

open Foundations Cslib SigabaNeo SigChallengeIDActiveCalls MACChallengeIDVerificationPort

theorem solution
    (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (corr : MAC.Correct q J)
    (n : ℕ) (hn : n∈q.msgLens) (k c z : W) (hk : k.length=q.keyLen) (hc : c.length=n)
    (signed : History) (stored : ∀ r ∈ signed,r.2 ∈ (MAC.sign q J k r.1).support) (won : Bool) :
    let B := cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
    ProbOracleComp.runWith (MAC.vqOracle q J k) (route p q.keyLen B signed c z) (signed,won) =
      (ID.verify2 p (mac p q J n) k c z).map (fun v =>
        let ok := v==encBit true
        (encBit ok,signed,won || (decide ((c,z)∉signed) && ok))) := by
  exact law p q J corr n hn k c z hk hc signed stored won
