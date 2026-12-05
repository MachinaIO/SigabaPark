import Definitions.Def_Foundations_Yao_HostPoint
import Definitions.Def_Foundations_Yao_RealMasks
import Definitions.Def_Foundations_Impl_Yao_AuthHyb

/-! A challenge-wire test reads one extra host bit so an overlong reply cannot
pass by sharing the PRF output prefix. The local machine runs the supplied PRF
on the candidate key and reserved point, then compares the two raw words. -/
namespace Foundations.Yao.AuthRedTest
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling GlueP GGMHM Turing

theorem eq_prefix {a b : List Bool} {n : ℕ} (ha : a.length ≤ n) :
    a = b.take (n+1) ↔ a = b := by
  by_cases hb : b.length ≤ n+1
  · rw [List.take_of_length_le hb]
  · have ht : (b.take (n+1)).length = n+1 := by simp [List.length_take,Nat.min_eq_left (by omega : n+1 ≤ b.length)]
    constructor <;> intro he <;> have := congrArg List.length he <;> omega

noncomputable def host (p : Params) (ι n B : ℕ) :=
  HostPoint.routine (zStar p ι) (n+1) B

theorem host_law (p : Params) (ι n B : ℕ) (h : List Bool → List Bool) (q acc st : List Bool)
    (hq : q.length ≤ B) (ha : acc.length ≤ B) (hs : st.length ≤ B) :
    Relay.FwdRuns (PRF.evalOracle (ι+3) (fun z => PMF.pure (h z))) (host p ι n B)
      (HostPoint.base q acc st) fun u => PMF.pure (HostPoint.base q
        (acc ++ MultiTapeTM.frame ((h (zStar p ι)).take (n+1))) st,u) :=
  HostPoint.realizes_point h q acc st ι p.gates n B false false false hq ha hs

def regs : List (Fin 42) := [1,2]
def compareWords : Prog 42 := .prim (.eq 2 1 41)
noncomputable def finish (κ : ℕ) := parseM regs compareWords (κ+3) (4*(κ+2)+2)

theorem run_finish (κ : ℕ) (b a : List Bool) (hb : b.length ≤ κ+2) (ha : a.length ≤ κ+2) :
    (finish κ).run (encodeTuple [b,a]) = PMF.pure [decide (a=b)] := by
  rw [finish,run_parseM _ (by unfold Reserved regs;decide) _ (by trivial) (by rfl) _ _ _ rfl
    (by intro w hw; simp at hw;rcases hw with rfl|rfl <;> omega)
    (by simp [GGM.length_encodeTuple']; omega)]
  simp [compareWords,run_prim,Prim.apply,regs,ld,updApp]

def budget (k κ ι n : ℕ) := MaskLoop.callBound k κ ι + 4*n+3 + (2*(n+1)+1)
noncomputable def machine (M : Machine) (k κ ι : ℕ) :=
  MaskLoop.machine (RealMasks.call M M.time) (finish M.time) (budget k κ ι M.time) 1

theorem run_machine {k κ ι : ℕ} {G : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) G F)
    (p : Params) (a : List Bool) (ha : a.length = κ) (h : List Bool → List Bool) :
    let n := (G.machine PRF.Alg.eval).time
    let z := zStar p ι
    let pw := PRF.paramsWord (prfParams k κ ι)
    (machine (G.machine PRF.Alg.eval) k κ ι).run
      (encodeTuple [encodeTuple [pw,a,z],(h z).take (n+1)]) =
      PMF.pure [decide (F a z = h z)] := by
  intro n z pw
  have hz : z.length = ι+3 := length_pt ..
  have he := hc a z ha hz
  rw [show PRF.eval (prfParams k κ ι) G a z = _ from Glue.out1_eq_map G PRF.Alg.eval rfl _ _] at he
  have hs : F a z ∈ (((G.machine PRF.Alg.eval).run (encodeTuple [pw,a,z])).map StreamCipher.dec1).support := by
    rw [he];simp
  obtain ⟨raw,hr,heq⟩ := (PMF.mem_support_map_iff ..).mp hs
  have hf : (F a z).length ≤ n := heq ▸ (ElGamalM.length_dec1_le raw).trans (MLoop.length_le_time_of_mem_run _ _ _ hr)
  let b := (h z).take (n+1)
  have hb : b.length ≤ n+1 := List.length_take_le ..
  let J : MaskLoop.Job := (encodeTuple [pw,a,z],F a z)
  have ht := MaskLoop.run_machine_acc (RealMasks.call (G.machine PRF.Alg.eval) n) (finish n) (budget k κ ι n)
    [J] (encodeTuple [b]) (by intro q hq; simp only [List.mem_singleton] at hq; subst q
                              simpa [J,List.take_of_length_le hf] using RealMasks.run_call hc a z ha hz n) (by
      simp [J,MaskLoop.budget,budget,MaskLoop.callBound,pw,ha,hz,
        Prog.encodeTuple_cons,Prog.encodeTuple_nil,MultiTapeTM.length_frame] at * <;> omega)
  change (machine _ k κ ι).run _ = _
  simpa only [machine,J,List.map_cons,List.map_nil,List.length_singleton,Prog.encodeTuple_cons,
    Prog.encodeTuple_nil,List.append_nil,List.append_assoc] using ht.trans (by
      rw [show encodeTuple [b] ++ encodeTuple (List.map Prod.snd [J]) = encodeTuple [b,F a z] by
            simp [J,Prog.encodeTuple_cons,Prog.encodeTuple_nil]]
      rw [run_finish _ _ _ (by omega) (by omega)]
      simp only [b,eq_prefix hf])

theorem cost_machine (M : Machine) (k κ ι : ℕ) :
    let B := budget k κ ι M.time
    (machine M k κ ι).cost ≤ KL*(B+1+(MaskLoop.rotateClock B+
      6*(MaskLoop.rotateProg.size+4)*3^4*3^0*Machine.entryBits 4 (MaskLoop.rotateProg.size+4) 0)
      + KM*((4*(M.time+2)+2)+2*(8*(M.time+3)+2)+1+2)^2+1)^8*
        (500000*M.cost*(KM*(M.time+(13*M.time+9)+(2*M.time+1)+(5*M.time+2)+3)^2))^6 := by
  apply (MaskLoop.cost_machine_le ..).trans
  gcongr
  · exact cost_parseM_le regs (show compareWords.LoopFree from trivial) _ _
  · exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_left _ (RealMasks.cost_normalize ..))

end Foundations.Yao.AuthRedTest
