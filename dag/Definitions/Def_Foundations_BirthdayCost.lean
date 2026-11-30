import Definitions.Def_Foundations_BirthdayEvaluator

namespace Foundations.BirthdayCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GlueP BirthdayEvaluator
abbrev C := GGMHM.KM + 6*3^42*65*241

def jobCount (B n k : ℕ) := 1+k*(1+(3*n+1)+1+1+(5*n+2)+1+(5*BirthdayJobs.argWidth B n+2)+
  (2*n+1)+(5*BirthdayJobs.jobWidth B n+2))

theorem jobs_count (B n k : ℕ) : (BirthdayJobs.code B n k).pcount = jobCount B n k := by
  induction k with
  | zero => simp [BirthdayJobs.code,Prog.nop,pcount,jobCount]
  | succ k ih =>
    simp only [BirthdayJobs.code,pcount,BirthdayJobs.emit,pcount_coinsL,pcount_frmN,pcount_mvL,ih]
    simp only [jobCount,Nat.succ_mul]; omega

def unpackCount (n t k : ℕ) := 1+k*(2+(8*(BirthdayUnpack.width n t+1)+2)+(8*(t+1)+2)+(2*n+1)+(2*t+1))

def prep (B n k : ℕ) := C*(B+jobCount B n k+2)^2
def post (k n t : ℕ) := 500000*(C*(BirthdayUnpack.bound k n t+unpackCount n t k+2)^2)*
  BirthdaySearchMachine.budget k n t
def hashed (c : ℕ) := 500000*c*(C*(20*(c+1))^2)
def stepBound (B n c : ℕ) := Carry.onFirstFactor (BirthdayJobs.jobWidth B n)*hashed c
def moveBound (L k s : ℕ) := C*(L+k*(2*s+1)+20*(s+1))^2

def total (B k n t c : ℕ) :=
  let L := listBound k B n
  let s := stepBound B n c
  500000*prep B n k*(GGMHM.KL*(L+k+moveBound L k s+post k n t+1)^8*s^6)

theorem cost (I : Impl CRHash.sig) (B k n t : ℕ) :
    (machine I B k n t).cost ≤ total B k n t (I.machine CRHash.Alg.hash).cost := by
  let M := I.machine CRHash.Alg.hash
  let c := M.cost
  let L := listBound k B n
  let s := stepBound B n c
  let S := step I B n
  let F := finish k n t
  let R := GenericThresholdSig.MapTape.moveM S.time (GenericThresholdSig.MapTape.budget S L k)
  have hp : (BirthdayJobs.machine B n k).cost ≤ prep B n k := by
    simpa [BirthdayJobs.machine,prep,jobs_count,C] using cost_boundedM_le _ (BirthdayJobs.lf B n k) B
  have hu : (BirthdayUnpack.machine k n t).cost ≤ C*(BirthdayUnpack.bound k n t+unpackCount n t k+2)^2 := by
    simpa [BirthdayUnpack.machine,BirthdayUnpack.pcount_code,pcount_rdN,unpackCount,C] using
      cost_boundedM_le _ (BirthdayUnpack.lf n t k) (BirthdayUnpack.bound k n t)
  have hf : F.cost ≤ post k n t :=
    (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) (BirthdaySearchMachine.cost ..))
  have ht : M.time ≤ c := M.time_le_cost
  have hd : (hashM I).cost ≤ hashed c := by
    apply (Machine.cost_andThenLin_le_mul M _).trans
    unfold hashed
    apply Nat.mul_le_mul_left
    apply (GenericThresholdDec.Wires.decode_cost M.time).trans
    gcongr
  have hs : S.cost ≤ s := (Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ hd)
  have hst : S.time ≤ s := S.time_le_cost.trans hs
  have hr : R.cost ≤ moveBound L k s := by
    apply (GenericThresholdSig.MapTape.move_cost ..).trans
    unfold moveBound GenericThresholdSig.MapTape.budget
    gcongr
  have hl : (GenericThresholdSig.MapTape.applyAll S F L k).cost ≤
      GGMHM.KL*(L+k+moveBound L k s+post k n t+1)^8*s^6 := by
    apply (MLoop.cost_loopMachine_le_pow ..).trans
    apply Nat.mul_le_mul
    · apply (GGMHM.loopC_le R F L k).trans
      gcongr
    · exact Nat.pow_le_pow_left hs _
  exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hl)

end Foundations.BirthdayCost
