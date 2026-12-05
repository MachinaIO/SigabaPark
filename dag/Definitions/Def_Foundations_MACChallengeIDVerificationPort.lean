import Definitions.Def_Foundations_SigChallengeIDSigningHistory
import Definitions.Def_Foundations_Impl_EtM

/-! # Forwarding weak-active verifier probes to MAC Attack Game 6.2

Previously signed pairs cannot be forwarded as fresh verification queries.
MAC correctness determines their answer locally. The public packet-length
test uses only key length. A new pair inside the cutoff reaches the actual
verification channel, including its update to the primitive win flag.
-/
namespace Foundations.MACChallengeIDVerificationPort
open SigabaNeo SigabaNeo.Tape.Prog Cslib SigChallengeID SigChallengeIDActiveCalls

abbrev W := List Bool
abbrev History := List (W × W)
def fits (p : ID.Params) (keyLen B : ℕ) (c z : W) : Bool :=
  decide (2*((ID.paramsWord p).length+keyLen+c.length+z.length)+4≤B)

noncomputable def route (p : ID.Params) (keyLen B : ℕ) (signed : History) (c z : W) :
    ProbOracleComp (fun _ : Fin 2 × W => W) W :=
  if fits p keyLen B c z then
    if (c,z)∈signed then pure (encBit true) else ProbOracleComp.query (MAC.verifyOp,encodeTuple [c,z])
  else pure (encBit false)

theorem honest (q : MAC.Params) (J : Impl MAC.sig) (corr : MAC.Correct q J) (k c z : W)
    (hk : k.length=q.keyLen) (hm : MAC.IsMsg q c) (hz : z ∈ (MAC.sign q J k c).support) :
    MAC.accepts q J k c z=PMF.pure true := by
  have h (b : Bool) (hb : b ∈ (MAC.accepts q J k c z).support) : b=true :=
    EtM.eq_of_apply_eq_one (corr k c hk hm) b ((PMF.mem_support_bind_iff ..).2 ⟨z,hz,hb⟩)
  ext b
  cases b
  · have empty : false ∉ (MAC.accepts q J k c z).support := fun hh => Bool.noConfusion (h false hh)
    simp [(PMF.apply_eq_zero_iff ..).2 empty]
  · simp [EtM.apply_eq_one_of_support _ _ h]

theorem law (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (corr : MAC.Correct q J)
    (n : ℕ) (hn : n∈q.msgLens) (k c z : W) (hk : k.length=q.keyLen) (hc : c.length=n)
    (signed : History) (stored : ∀ r ∈ signed,r.2 ∈ (MAC.sign q J k r.1).support) (won : Bool) :
    let B := cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
    ProbOracleComp.runWith (MAC.vqOracle q J k) (route p q.keyLen B signed c z) (signed,won) =
      (ID.verify2 p (mac p q J n) k c z).map (fun v =>
        let ok := v==encBit true
        (encBit ok,signed,won || (decide ((c,z)∉signed) && ok))) := by
  intro B
  have len : (encodeTuple [ID.paramsWord p,k,c,z]).length =
      2*((ID.paramsWord p).length+q.keyLen+c.length+z.length)+4 := by
    simp [encodeTuple_cons,encodeTuple_nil,hk];omega
  have call := (calls p (MAC.paramsWord q) n q.keyLen (PasswordMoves.draw p q.keyLen)
    (J.machine MAC.Alg.sign) (J.machine MAC.Alg.verify) (J.deterministic _ rfl) k c z hk.le).2
  change ID.verify2 p (mac p q J n) k c z = if (encodeTuple [ID.paramsWord p,k,c,z]).length≤B then _ else _ at call
  rw [call,len]
  have msg : MAC.IsMsg q c := show c.length ∈ _ by rwa [hc]
  have parse : decodeArgs 2 (encodeTuple [c,z])=some [c,z] := CPACipher.decodeArgs_encodeTuple [c,z]
  by_cases capOK : 2*((ID.paramsWord p).length+q.keyLen+c.length+z.length)+4≤B
  · simp only [route,fits,capOK,decide_true,ite_true]
    by_cases old : (c,z)∈signed
    · rw [if_pos old,ProbOracleComp.runWith_pure]
      have htag : z ∈ (MAC.sign q J k c).support := stored (c,z) old
      have yes := honest q J corr k c z hk msg htag
      change ((MAC.verify q J k c z).map MAC.Accepts)=_ at yes
      rw [MAC.verify,Glue.out1_eq_map J MAC.Alg.verify rfl] at yes
      have mapped := congrArg (PMF.map (fun b => (encBit b,signed,won))) yes
      rw [PMF.map_comp,PMF.pure_map] at mapped
      simpa [old,output,MAC.Accepts,encBit,Function.comp_def,Bool.beq_eq_decide_eq,StreamCipher.dec1,PMF.map_comp] using mapped.symm
    · simp (config:={decide:=true}) only [if_neg old,ProbOracleComp.runWith_query,MAC.vqOracle,MAC.verifyOp,
        MAC.signOp,ite_false,parse,msg,old,not_false_eq_true,and_self,ite_true,decide_true,Bool.true_and,
        MAC.accepts,MAC.verify,Glue.out1_eq_map J MAC.Alg.verify rfl,PMF.map_comp]
      simp only [Function.comp_def,MAC.Accepts,StreamCipher.dec1,encBit,Bool.beq_eq_decide_eq]
      congr 1
  · simp [route,fits,capOK,ProbOracleComp.runWith_pure,encBit]

end Foundations.MACChallengeIDVerificationPort
