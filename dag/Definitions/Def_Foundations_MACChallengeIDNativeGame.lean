import Definitions.Def_Foundations_MACChallengeIDTerminalGame
import Definitions.Def_Foundations_SigChallengeIDHostExecution

/-! # The complete two-level MAC simulator inside the native terminal-submission machine -/
namespace Foundations.MACChallengeIDNativeGame
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open SigChallengeIDControlPorts (W)
open VerificationReplay (Signed)
open MACChallengeIDCachedGame (cutoff)
open MACChallengeIDOraclePackets (mode)
open SigChallengeIDHostState (initial session)
open SigChallengeIDFirstWitnessTape (savedWord)
open MACChallengeIDVerificationPort (fits route)

noncomputable def bound (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) :=
  SigChallengeIDActiveCalls.cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
noncomputable def oracle (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (k : W) :=
  MACChallengeIDCachedMachine.oracle (MAC.vqOracle q J k) (cutoff p q.keyLen (bound p q J n))

theorem probe (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (k c z : W)
    (log : Signed) (u : Signed × Bool) :
    oracle p q J n k (1,encodeTuple [c,z]) (log.reverse,u) =
      (ProbOracleComp.runWith (MAC.vqOracle q J k) (route p q.keyLen (bound p q J n) log c z) u).map
        fun r => (r.1,log.reverse,r.2) := by
  let B := bound p q J n
  let w := encodeTuple [c,z]
  have e := MACChallengeIDCachedGame.canonical p q.keyLen B c z log
  change mode (cutoff p q.keyLen B) w log.reverse=_ at e
  change (match mode (cutoff p q.keyLen B) w log.reverse with
    | some v => PMF.pure ([v],log.reverse,u)
    | none => (MAC.vqOracle q J k (1,w) u).map (fun (r : W × Signed × Bool) => (r.1.take 1,log.reverse,r.2)))=_
  rw [e]
  unfold route
  by_cases cap : fits p q.keyLen B c z
  · simp only [B] at cap ⊢
    simp only [cap,ite_true]
    by_cases old : (c,z)∈log
    · simp [old,ProbOracleComp.runWith_pure,encBit]
    · simp only [old,ite_false,ProbOracleComp.runWith_query]
      apply Probability.PMF.map_congr_on_support
      intro r hr
      rw [List.take_of_length_le (MACChallengeIDSubmit.verify_length q J k w u r hr)]
  · simp only [B] at cap ⊢
    simp [cap,ProbOracleComp.runWith_pure,encBit]

theorem accepts (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (k : W) :
    SigChallengeIDHostExecution.AcceptBound (oracle p q J n k) (bound p q J n) := by
  rintro c z ⟨s,u⟩ r hr h
  let w := encodeTuple [c,z]
  let B := bound p q J n
  by_contra bad
  have no : ¬w.length≤cutoff p q.keyLen B := by dsimp [cutoff];dsimp [w,B];omega
  have e : mode (cutoff p q.keyLen B) w s=some false := by simp [mode,no]
  change r∈(match mode (cutoff p q.keyLen B) w s with
    | some v => PMF.pure ([v],s,u)
    | none => (MAC.vqOracle q J k (1,w) u).map (fun (r : W × Signed × Bool) => (r.1.take 1,s,r.2))).support at hr
  rw [e] at hr
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  simp [encBit] at h

noncomputable def host (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (A : Machine 5) :=
  SigChallengeIDHostExecution.machine true (ID.paramsWord p) n (J.machine MAC.Alg.sign).time
    (encodeTuple [ID.paramsWord p,[]]).length (MAC.paramsWord q).length (bound p q J n) A
noncomputable def adversary (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (A : Machine 5) :=
  MACChallengeIDTerminalGame.adv q J (cutoff p q.keyLen (bound p q J n)) (host p q J n A)

theorem experiment (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (A : Machine 5) :
    MAC.vqExp q J (adversary p q J n A) =
      (uniformWord q.keyLen).bind fun k =>
        (A.runWith (session (oracle p q J n k) true n (J.machine MAC.Alg.sign).time)
          (encodeTuple [ID.paramsWord p,[]]) (initial [],[],[],false)).bind fun r =>
            match r.2.1.saved with
            | none => PMF.pure r.2.2.2.2
            | some (c,z) => (MAC.vqOracle q J k (MAC.verifyOp,encodeTuple [c,z]) r.2.2.2).map fun y => y.2.2 := by
  rw [adversary,MACChallengeIDTerminalGame.experiment]
  congr 1
  funext k
  have h := SigChallengeIDHostExecution.run (oracle p q J n k) true (ID.paramsWord p) n (J.machine MAC.Alg.sign).time
    (encodeTuple [ID.paramsWord p,[]]).length (MAC.paramsWord q).length (bound p q J n) A (MAC.paramsWord q)
    (([],[],false) : Signed × Signed × Bool) (le_refl _) (le_refl _) (accepts p q J n k)
  change (host p q J n A).runWith _ _ _=_ at h
  change ((host p q J n A).runWith (oracle p q J n k) (MAC.paramsWord q) ([],[],false)).bind _=_
  rw [h,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro r _
  exact MACChallengeIDTerminalGame.candidate q J k r.2.1.saved r.2.2.2

end Foundations.MACChallengeIDNativeGame
