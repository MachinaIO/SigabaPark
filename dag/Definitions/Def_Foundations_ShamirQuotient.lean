import Definitions.Def_Foundations_BezoutInverseMachine

/-! # Runtime binary quotient for the complementary coefficient in Shamir's trick
Boneh–Shoup Theorem 10.6, p. 416. A W-bit dividend followed by a W-bit runtime
divisor is loaded on the Euclidean register file. Restoring division accumulates
the quotient modulo a power of two strictly exceeding the dividend. -/
namespace Foundations.ShamirQuotient
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo
open RSATDF.MRProg RSATDF.InvModP NumberKit

def K (W : ℕ) := 2*W+2
def modulus (W : ℕ) := 2^(W+1)
def base (W : ℕ) : Regs :=
  Function.update (Function.update (fun _ => []) iN (toBits (K W) (modulus W))) iS1 (toBits (K W) 1)

def load (W : ℕ) : Prog NT :=
  moveN (reg iREM) (reg iA) W ⨾ emitW (reg iREM) (List.replicate (W+2) false) ⨾
  emitW (reg iD) (List.replicate W false) ⨾ moveN (reg iD) (reg iA) W ⨾
  emitW (reg iD) [false,false] ⨾ emitW (reg iN) (toBits (K W) (modulus W)) ⨾
  emitW (reg iS1) (toBits (K W) 1) ⨾ emitW (reg iTT) (toBits (K W) 0) ⨾
  emitW (reg iCI) (List.replicate (W+1) false)

def division := loop (reg iCI) divBody
def code (W : ℕ) := load W ⨾ division

noncomputable def machine (W : ℕ) := (XProg.prog (code W)).toMachineB (reg iA) (reg iTT) (2*W)

private theorem moving (i j : Fin NR) (h : i ≠ j) (W : ℕ) (r : Regs) :
    run (moveN (reg i) (reg j) W) (G r) =
      G (Function.update (Function.update r i (r i ++ (r j).take W)) j ((r j).drop W)) := by
  rw [run_moveN (fun e => h (reg_inj e)),G_reg,G_reg,update_G,update_G]

theorem loaded (W R d : ℕ) (hR : R < 2^W) (hd : d < 2^W) :
    run (load W) (inputStore (reg iA) (toBits W R ++ toBits W d)) =
    G (Function.update (setD (base W) (R,d*2^W,0)) iCI (List.replicate (W+1) false)) := by
  have hi (x : List Bool) : inputStore (reg iA) x = G (Function.update (fun _ => []) iA x) := by
    rw [← update_G,G_blank]; rfl
  have htake : (toBits W R ++ toBits W d).take W = toBits W R := by
    simpa using List.take_append_length (l₁ := toBits W R) (l₂ := toBits W d)
  have hdrop : (toBits W R ++ toBits W d).drop W = toBits W d := by
    simpa using List.drop_append_length (l₁ := toBits W R) (l₂ := toBits W d)
  have hShift : (List.replicate W false ++ toBits W d) ++ [false,false] = toBits (K W) (d*2^W) := by
    rw [Nat.mul_comm d, toBits_two_pow_mul W (K W) d (by unfold K; omega),List.append_assoc]
    congr 1
    apply word_eq (by simp [K]; omega)
    simpa only [val_append_false] using (show val (toBits W d ++ [false,false]) = d by
      rw [show [false,false] = List.replicate 2 false by rfl,val_append_rep,toBits_lt hd])
  simp only [load,hi,run_seq,moving _ _ (by decide : iREM ≠ iA),moving _ _ (by decide : iD ≠ iA),
    run_emitR]
  apply congrArg G
  funext j
  have hnil : (toBits W d).drop W = [] := List.drop_eq_nil_iff.mpr (by simp)
  fin_cases j <;> simp (config := {decide := true}) [setD,base,Function.update_apply,
    htake,hdrop,hnil,List.take_of_length_le,widen_eq hR,hShift,K]

theorem div_run (W R d : ℕ) (hR : R < 2^W) (hd : d < 2^W) (hp : 0 < d) :
    run (code W) (inputStore (reg iA) (toBits W R ++ toBits W d)) (reg iTT) =
      toBits (K W) (R/d) := by
  have hn : 2^(W+1) < 2^(K W) := Nat.pow_lt_pow_right (by decide) (by unfold K; omega)
  have h1 : 1 < 2^(W+1) := by rw [pow_succ]; have := Nat.two_pow_pos W; omega
  have hNL : ((base W) iN).length = K W := by simp (config := {decide := true}) [base,Function.update_apply]
  have hnV : val ((base W) iN) = modulus W := by simp (config := {decide := true}) [base,Function.update_apply,modulus,toBits_lt hn]
  have hsV : val ((base W) iS1) = 1 := by simp [base,toBits_lt (h1.trans hn)]
  have hmul : d*2^W < 2^(K W) := by
    apply (Nat.mul_lt_mul_of_pos_right hd (Nat.two_pow_pos W)).trans_le
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by unfold K; omega)
  have hRV : R < 2^(K W) := hR.trans_le (Nat.pow_le_pow_right (by decide) (by unfold K; omega))
  have hi : DivI (setD (base W) (R,d*2^W,0)) := by
    constructor <;> simp (config := {decide := true}) [setD,base,Function.update_apply,modulus,
      toBits_lt hn,toBits_lt (h1.trans hn),toBits_lt (show 0 < 2^(K W) by positivity), h1]
    all_goals first | (intro h; have hh := congrArg List.length h; simp [K] at hh)
                    | (rw [← pow_succ']; apply Nat.pow_le_pow_right (by decide); unfold K; omega)
  have hx : BndD (base W) (R,d*2^W,0) := by
    simp [BndD,hNL,hnV,hRV,hmul,modulus]
  rw [code,run_seq,loaded W R d hR hd,division,run_divLoop _ _ _ hi hx (by rw [hnV]; exact Nat.two_pow_pos _),
    G_reg,Function.update_of_ne (by decide : iTT ≠ iCI),hnV,hsV,List.length_replicate,dStep_result _ _ _ _ _ hp hR]
  have hq : R/d < modulus W := (Nat.div_le_self ..).trans_lt (hR.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [setD,hNL,Nat.mod_eq_of_lt hq]


theorem flags (W : ℕ) : (load W).LoopFree ∧ (load W).CoinFree ∧ (load W).WF := by
  refine ⟨⟨?_,loopFree_emitW ..,loopFree_emitW ..,?_,loopFree_emitW ..,loopFree_emitW ..,
    loopFree_emitW ..,loopFree_emitW ..,loopFree_emitW ..⟩,?_,?_,⟩
  · induction W with
    | zero => trivial
    | succ W ih => exact ⟨trivial,trivial,ih⟩
  · induction W with
    | zero => trivial
    | succ W ih => exact ⟨trivial,trivial,ih⟩
  · repeat' first | apply coinFree_moveN | apply coinFree_emitW | apply coinFree_seq | rfl
  · exact ⟨wf_moveN ..,wf_emitW ..,wf_emitW ..,wf_moveN ..,wf_emitW ..,wf_emitW ..,wf_emitW ..,
      wf_emitW ..,wf_emitW ..⟩

theorem run_machine (W R d : ℕ) (hR : R < 2^W) (hd : d < 2^W) (hp : 0 < d) :
    (machine W).run (toBits W R ++ toBits W d) = PMF.pure (toBits (K W) (R/d)) := by
  rw [machine,XProg.run_toMachineB (.prog (code W)) (show (code W).WF from
    ⟨(flags W).2.2,wf_of_wfB (by decide)⟩),Kit.law_eq_run_flat_of_coinFree (.prog (code W))
    (coinFree_seq (flags W).2.1 (by rfl)),PMF.pure_map,List.take_of_length_le (by simp;omega)]
  exact congrArg PMF.pure (div_run W R d hR hd hp)

def count (W : ℕ) := 13*W+21
def width (W : ℕ) := 2*W+1+count W
def states (W : ℕ) := 60*count W+division.size+2*W+5
def bound (W : ℕ) := (2*(2*W+1)+2)+count W*(2*width W+5)+tbC division*(width W+1)^tbD division+
  (2*width W+2)+6*states W*3^47*(192+states W)

private theorem move_count (i j : Fin NT) : ∀ W, (moveN i j W).pcount = 2*W+1
  | 0 => rfl
  | W+1 => by change 1+(1+(moveN i j W).pcount)=_; rw [move_count];omega

theorem cost (W : ℕ) : (machine W).cost ≤ bound W := by
  have hlf := (flags W).1
  have hc : (load W).pcount ≤ count W := by
    simp [load,pcount,move_count,RSATDF.MRProg.pcount_emitW,K,count];omega
  have hng : division.NoGrow := rfl
  let cap := 2*W+1
  let m := lenBound (load W) cap
  have hm : m ≤ width W := by
    have := lenBound_le_pcount _ hlf cap
    dsimp [m,width,cap] at *; omega
  have ht := timeBound_le_pcount _ hlf cap
  have ht2 := ht.trans (Nat.mul_le_mul hc (by dsimp [width,cap]; omega : 2*(cap+(load W).pcount)+5 ≤ 2*width W+5))
  have ht' : timeBound (code W) cap ≤
      count W*(2*width W+5)+tbC division*(width W+1)^tbD division := by
    change timeBound (load W) cap + timeBound division m ≤ _
    apply Nat.add_le_add ht2
    exact (timeBound_le division hng m).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _))
  have hl : lenBound (code W) cap ≤ width W := by
    change lenBound division m ≤ _
    rw [lenBound_eq division hng]; exact hm
  have hi : ∀ i, inputBound (reg iA) cap i ≤ cap := by
    intro i; simp [inputBound, Function.update_apply]; split <;> omega
  obtain ⟨h1,h2⟩ := Kit.xubp_prog (ubp_global (code W) cap) _ hi
  have htime : (machine W).time ≤ (2*(2*W+1)+2) +
      (count W*(2*width W+5)+tbC division*(width W+1)^tbD division) + (2*width W+2) := by
    rw [machine,XProg.time_toMachineB,XProg.totalTimeB]
    apply Nat.add_le_add (Nat.add_le_add_left (h1.trans ht') _)
    have hlen := (h2 (reg iTT)).trans hl
    dsimp only [cap] at hlen
    omega
  let ns := (code W).size+(2*W+3)+2
  have hs : ns ≤ states W := by
    have h := size_le_pcount _ hlf
    change (load W).size + division.size + (2*W+3) + 2 ≤ _
    unfold states; omega
  have hb : Machine.entryBits 47 ns 0 ≤ 192+states W := by
    have h : ns.size ≤ ns := Nat.size_le.mpr Nat.lt_two_pow_self
    simp [Machine.entryBits]; omega
  have hd : (machine W).descLen ≤ 6*states W*3^47*(192+states W) := by
    rw [machine,XProg.descLen_toMachineB,XProg.card_state,XProg.size_prog]
    change 6*ns*3^47*3^0*Machine.entryBits 47 ns 0 ≤ _
    simp only [pow_zero,mul_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)) hb
  change (machine W).time+(machine W).descLen ≤ _
  unfold bound
  omega

end Foundations.ShamirQuotient
