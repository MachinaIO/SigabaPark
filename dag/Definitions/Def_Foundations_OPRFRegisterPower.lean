import Definitions.Def_Foundations_ThresholdPowerProductCost

/-! # Variable-base, variable-exponent receiver instruction for §11.6.3
The tape takes three fixed-width little-endian limbs and returns
the multiplier times the base raised to the exponent modulo the public modulus.
The same instruction serves exponent arithmetic modulo q and group arithmetic
modulo p. Its clock and program description are bounded by one uniform polynomial. -/
namespace Foundations.OPRFRegisterPower
open SigabaNeo SigabaNeo.Tape Prog SigabaNeo.Lattices.Algo ModArith
open ThresholdPowerProductTape (reg core Budget straight combineBudget)

def load (w m : ℕ) : Prog 29 :=
  NumberKit.moveN 4 28 w ⨾ NumberKit.moveN 1 28 w ⨾ NumberKit.moveN 2 28 w ⨾ putW 3 (toBits w m)

def code (w m : ℕ) := load w m ⨾ core
noncomputable def machine (w m : ℕ) := (code w m).toMachine 28 0 (3*w)
def num (w n : ℕ) := toBits w n

theorem flags (w m : ℕ) : (load w m).LoopFree ∧ (code w m).WF ∧ (code w m).CoinFree := by
  have mv (i : Fin 29) := (NextBitHandler.moveFlags i 28 w).1
  have lf : (load w m).LoopFree := ⟨mv _,mv _,mv _,loopFree_putW ..⟩
  have cf (i : Fin 29) := NumberKit.coinFree_moveN i (28 : Fin 29) w
  have cp := Prog.coinFree_mapP reg (DHM.coinFree_of_noGrow noGrow_powModP)
  refine ⟨lf,⟨⟨NumberKit.wf_moveN ..,NumberKit.wf_moveN ..,NumberKit.wf_moveN ..,wf_putW ..⟩,
    WF.map (Fin.castSucc_injective _) wf_powModP⟩,?_⟩
  simpa only [code,load,core,CoinFree,coinFreeB,Bool.and_eq_true] using
    And.intro (And.intro (cf 4) ⟨cf 1,cf 2,coinFree_putW (3:Fin 29) (toBits w m)⟩) cp

theorem run (w m s b e : ℕ) (room : 2*m≤2^w) (hs : s<m) (hb : b<m) (he : e<2^w) :
    (machine w m).run (num w s ++ num w b ++ num w e) = PMF.pure (num w (s*b^e%m)) := by
  have hm : m<2^w := by omega
  have wp : 0<w := by cases w with
                       | zero => simp at room;omega
                       | succ => omega
  let x := num w s ++ num w b ++ num w e
  let t := Prog.run (load w m) (inputStore (28:Fin 29) x)
  have loaded : t = Function.update (Function.update (Function.update (Function.update
      (Function.update (inputStore (28:Fin 29) x) 4 (num w s)) 1 (num w b)) 2 (num w e)) 28 []) 3 (num w m) := by
    unfold t load
    simp [run_seq, NumberKit.run_moveN (by decide : (4:Fin 29) ≠ 28),
      NumberKit.run_moveN (by decide : (1:Fin 29) ≠ 28),NumberKit.run_moveN (by decide : (2:Fin 29) ≠ 28),
      run_putW,x,inputStore,num,List.append_assoc,Function.update_comm,
      List.take_of_length_le (by simp : (toBits w e).length ≤ w),
      List.drop_eq_nil_of_le (by simp : (toBits w e).length ≤ w)]
  have clean (i : Fin 28) (hi : 5 ≤ i.val) : t (reg i)=[] := by
    have ne (j : Fin 29) (hj : j.val<5 ∨ j.val=28) : reg i ≠ j := by
      intro eq; have h := congrArg Fin.val eq; change i.val=j.val at h; have := i.isLt; omega
    simp [loaded,inputStore,Function.update_of_ne,ne _ (by decide : (28:Fin 29).val<5 ∨ _),
      ne _ (by decide : (4:Fin 29).val<5 ∨ _),ne _ (by decide : (1:Fin 29).val<5 ∨ _),
      ne _ (by decide : (2:Fin 29).val<5 ∨ _),ne _ (by decide : (3:Fin 29).val<5 ∨ _)]
  have hl : x.length ≤ 3*w := by simp [x,num];omega
  have hf := flags w m
  rw [machine,run_toMachine _ hf.2.1 _ _ _ _ hl,law_eq_run_of_coinFree _ hf.2.2,PMF.pure_map]
  change PMF.pure (Prog.run core t 0)=_
  have pow := run_map_powModP (u:=reg) (Fin.castSucc_injective _) t clean
    (by simp [reg,loaded,num]) (by simp [reg,loaded,num])
    (by intro z;have h := congrArg List.length z; simp [reg,loaded,num] at h;omega)
    (by simpa [reg,loaded,num,toBits_lt_val hm,toBits_lt_val (hb.trans hm)] using hb)
    (by simpa [reg,loaded,num,toBits_lt_val hm,toBits_lt_val (hs.trans hm)] using hs)
    (by simpa [reg,loaded,num,toBits_lt_val hm] using room)
  rw [core,pow]
  simp [reg,loaded,num,powModW,toBits_lt_val hm,toBits_lt_val he,toBits_lt_val (hb.trans hm),toBits_lt_val (hs.trans hm)]

theorem cost (w m : ℕ) :
    (machine w m).cost ≤ 100000000000000000000000000*(10*w+16)^5 := by
  let c := 7*w+6
  have B : Budget (code w m) c := by
    have ld : Budget (load w m) (7*w+5) := straight (flags ..).1 (by
      simp [load,pcount,(NextBitHandler.moveFlags (4:Fin 29) 28 w).2,
        (NextBitHandler.moveFlags (1:Fin 29) 28 w).2,(NextBitHandler.moveFlags (2:Fin 29) 28 w).2];omega)
    have pB : Budget core 1 := by
      constructor
      · simp [core,size_map,(bounds_powModP 0).2.2]
      · intro L;have z := bounds_powModP L
        simp only [core,lenBound_map,timeBound_map,z.1,one_mul]
        exact ⟨by omega,z.2.1.trans (by gcongr <;> omega)⟩
    convert combineBudget ld pB using 1 <;> first | rfl | (dsimp [c];omega)
  have hs : (code w m).size+4≤18000*c+4 := by have := B.1;omega
  have entry : Machine.entryBits 29 ((code w m).size+4) 0 ≤ 120+(18000*c+4) := by
    have hz : ((code w m).size+4).size ≤ (code w m).size+4 := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [Machine.entryBits,Nat.size_zero,Nat.mul_zero,Nat.add_zero];omega
  obtain ⟨l,t⟩ := B.2 (3*w)
  simp only [machine,cost_toMachine,totalTime,pow_zero,Nat.mul_one]
  calc
    _ ≤ 2*(3*w)+2+c*(2000*(3*w+c+1)^4)+(2*(3*w+c)+2)+6*(18000*c+4)*3^29*(120+(18000*c+4)) := by gcongr
    _ ≤ _ := by unfold c;ring_nf;omega

end Foundations.OPRFRegisterPower
