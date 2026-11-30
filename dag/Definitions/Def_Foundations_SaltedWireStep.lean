import Definitions.Def_Foundations_SaltedCommitTape
import Definitions.Def_Foundations_SaltedTargetRelay

/-! # Native challenger transaction for the raw commitment tape

An unselected signing slot can send an invalid dummy and draw a local salt.
The reply distribution and final TCR challenger state agree with a silent
local draw. A selected legal slot uses the external salt for signing. -/
namespace Foundations.SaltedWireStep
open SigabaNeo Cslib Cslib.Probability.PMF SaltedTargetRelay SaltedCommitTape

def schedule (j n fuel : ℕ) := List.ofFn fun i : Fin fuel => decide (j=n+i.val)
theorem head (j n f : ℕ) : (schedule j n (f+1)).headD false=decide (j=n) := by simp [schedule,List.ofFn_succ]
theorem tail (j n f : ℕ) : (schedule j n (f+1)).tail=schedule j (n+1) f := by
  simp only [schedule,List.ofFn_succ,List.tail_cons]
  congr 1;funext i;congr 2;simp;omega

theorem dummyReply (p : TCRHash.Params) (st : Option (W × W)) :
    TCRHash.tcrOracle p (0,dummy p) st=PMF.pure ([],st) := by cases st <;> simp [TCRHash.tcrOracle,invalid]

noncomputable def response (p : TCRHash.Params) (take : Bool) (m : W) (st : Option (W × W)) :=
  (TCRHash.tcrOracle p (0,if take then m else dummy p) st).bind fun out =>
    if take then PMF.pure out else (uniformWord p.keyLen).map fun r => (r,out.2)

theorem sample (p : TCRHash.Params) (j : ℕ) (l : Log) (m : W) (legal : TCRHash.IsMsg p m) (f : ℕ) :
    response p ((schedule j l.length (f+1)).headD false) m l[j]? =
      (uniformWord p.keyLen).map fun r => (r,(l++[(m,r)])[j]?) := by
  rw [← plant p j l m legal,head]
  by_cases eq : j=l.length
  · simp [response,eq,choose,ProbOracleComp.runWith_query]
  · simp [response,eq,choose,ProbOracleComp.runWith_sample,saltLaw,dummyReply]

theorem raw (p : TCRHash.Params) (j n f N : ℕ) (m : W)
    (bound : f+1≤N) (hm : m.length≤N) (hd : (dummy p).length≤N) :
    (machine p N).run (encodeTuple [schedule j n (f+1),m]) =
      PMF.pure (encodeTuple [
        if TCRHash.IsMsg p m ∧ j=n then m else dummy p,
        EtMM.flagW (decide (TCRHash.IsMsg p m ∧ j=n)),EtMM.flagW (decide (TCRHash.IsMsg p m)),
        if TCRHash.IsMsg p m then schedule j (n+1) f else schedule j n (f+1),m]) := by
  rw [law p N _ m (by simpa [schedule] using bound) hm hd]
  simp only [packet,head,tail]
  by_cases good : TCRHash.IsMsg p m <;> by_cases eq : j=n <;> simp [good,eq]
end Foundations.SaltedWireStep
