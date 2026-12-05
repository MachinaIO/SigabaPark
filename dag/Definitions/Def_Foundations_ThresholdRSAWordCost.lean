import Definitions.Def_Foundations_ThresholdRSAWordPort

/-! End-to-end tape cost of the concrete RSA auxiliary reduction. The
numerical budget replaces every key and modulus literal with its public
width before charging the forwarding machine. It applies uniformly over
all ciphertexts, masks, corruption choices and adaptive adversaries. -/
namespace Foundations.ThresholdRSAWordCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo ShamirRoot RSAHashWires RSAHashStages
open ThresholdRSAWordPort ThresholdRSAAuxPort
variable {n : ℕ} [NeZero n]

noncomputable def auxBound (rp : RSA.Params) (b e : ℕ) :=
  ∑ i : Fin 3,(ThresholdRSAAuxPort.machine rp 1 b e i).bound

theorem independent (rp : RSA.Params) (b e : ℕ) (i : Fin 3) :
    (ThresholdRSAAuxPort.machine rp n b e i).bound = (ThresholdRSAAuxPort.machine rp 1 b e i).bound := by
  simp only [ThresholdRSAAuxPort.machine,finish,ShamirRoot.seq,save,first,route,routeN,draw,powArg,shareArg,
    width,tuple,length_toBits]
  
noncomputable def localCost (rp : RSA.Params) (b e : ℕ) :=
  500000*headM.cost*(500000*RSAHashWires.bound 1 (4*e+11)*auxBound rp b e)

theorem local_le (rp : RSA.Params) (b e : ℕ) (i : Fin 3) (k : ℤ × ℤ) :
    (service rp n b e i k).cost ≤ localCost rp b e := by
  have len : (sendBits e k).length=4*e+11 := by
    simp [sendBits,keyFields,encodeTuple_cons,encodeTuple_nil];omega
  have hr := RSAHashWires.cost 1 (sendBits e k) _ len.le
  have hm := (ThresholdRSAAuxPort.machine rp n b e i).cost
  rw [independent] at hm
  have hd : (ThresholdRSAAuxPort.machine rp n b e i).M.cost≤auxBound rp b e :=
    hm.trans (Finset.single_le_sum (f:=fun j => (ThresholdRSAAuxPort.machine rp 1 b e j).bound)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_left _ ((Machine.cost_andThenLin_le_mul ..).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hd)))

noncomputable def overhead (D R z : ℕ) :=
  let j := D+R+z+1
  let Y := 4*(CSM.nn (NonceRouteWorkspace.carrier 0)+4096*j)+4+2*NonceSealTape.glueBudget j+
    NonceTerminalLocal.localBudget j z+max R z
  CSM.RedJointCost.factorFor 2 1*Y^20

theorem cost (A : Machine 2) (R : ℕ) (rp : RSA.Params) (b e : ℕ) (i : Fin 3) (k : ℤ × ℤ) :
    (attacker A R rp n b e i k).cost≤overhead A.time R (localCost rp b e)*A.cost := by
  let F := service rp n b e i k
  let Z := localCost rp b e
  have hf : F.cost≤Z := local_le rp b e i k
  have ht := F.time_le_cost.trans hf
  have hj : NonceTerminalRoutines.span A.time R F ≤ A.time+R+Z+1 := by unfold NonceTerminalRoutines.span;omega
  apply (ThresholdRSAForward.cost ..).trans
  unfold overhead NonceTerminalCost.budget NonceSealTape.glueBudget NonceTerminalLocal.localBudget
    NonceTerminalLocal.rawCost NonceSealTape.width
  dsimp only
  change CSM.RedJointCost.factorFor 2 1 * _ ^ 20 * A.cost ≤ CSM.RedJointCost.factorFor 2 1 * _ ^ 20 * A.cost
  gcongr
  unfold NonceSealTape.glueBudget NonceSealTape.width
  gcongr

end Foundations.ThresholdRSAWordCost
