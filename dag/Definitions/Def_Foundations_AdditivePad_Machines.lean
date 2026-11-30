import Definitions.Def_Foundations_DLHash_Machines
import Definitions.Def_Foundations_DLHash_Post
import Definitions.Def_Foundations_ShannonSecrecy

/-! # Addition and subtraction modulo an arbitrary public modulus

An input consists of a fixed-width key followed by a fixed-width message.
The signed multiplier is one for encryption and minus one for decryption.
The extra register bit supplies the headroom required by modular addition.
-/
namespace Foundations.AdditivePad
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.DHM Foundations.SchnorrM SchnorrImpl NumberKit

def width (n : ℕ) := n.size+1
def word (n x : ℕ) := toBits (width n) x
def multiplier (n : ℕ) (dec : Bool) := if dec then n-1 else 1%n

def setup (n : ℕ) (dec : Bool) : Prog 42 :=
  emitW 4 (word n n) ⨾ emitW 5 (word n (multiplier n dec)) ⨾
    moveN 6 0 (width n) ⨾ moveN 7 0 (width n)
def mulRegs : Fin 20 → Fin 42 := ![8,6,5,4,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25]
def addRegs : Fin 13 → Fin 42 := ![1,8,7,4,10,11,12,13,14,15,16,17,18]
def core : Prog 42 := map mulRegs ModArith.mulModP ⨾ map addRegs ModArith.addModP
def post : Prog 42 := .prim (.clear 0)
theorem shape (n : ℕ) (d : Bool) :
    Shape 0 (setup n d) core post (1+pcount (setup n d)) 1 where
  lf_setup := ⟨lf_emitW _ _,lf_emitW _ _,DLHashM.lf_moveN _ _ _,DLHashM.lf_moveN _ _ _⟩
  cf_setup := cf_seq (coinFree_emitW _ _) (cf_seq (coinFree_emitW _ _) (cf_seq (coinFree_moveN _ _ _) (coinFree_moveN _ _ _)))
  wf_setup := ⟨wf_emitW _ _,wf_emitW _ _,wf_moveN _ _ _,wf_moveN _ _ _⟩
  ng_core := rfl
  wf_core := ⟨WF.map (show Function.Injective mulRegs by decide) ModArith.wf_mulModP,
    WF.map (show Function.Injective addRegs by decide) ModArith.wf_addModP⟩
  tbC_core := by simp only [core,tbC,Prog.tbC_map,ModArith.tbC_mulModP,tbC_addModP]; decide
  tbD_core := by simp only [core,tbD,Prog.tbD_map,ModArith.tbD_mulModP,tbD_addModP]; decide
  lf_post := trivial
  cf_post := rfl
  wf_post := trivial
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def machine (n : ℕ) (d : Bool) := machB 0 (setup n d) core post (2*width n)

theorem run_machine (n : ℕ) (hn : 0 < n) (d : Bool) (k m : ℕ) (hk : k < n) (hm : m < n) :
    (machine n d).run (word n k ++ word n m) = PMF.pure (word n ((k*multiplier n d+m)%n)) := by
  have hNs : n < 2^n.size := Nat.lt_size_self n
  have h2 : 2*n ≤ 2^(width n) := by rw [width,pow_succ]; omega
  have he : n < 2^(width n) := by omega
  have mult : multiplier n d < n := by cases d <;> simp [multiplier,Nat.mod_lt _ hn] <;> omega
  have vv (x : ℕ) (h : x < 2^(width n)) : val (word n x) = x := ModArith.toBits_lt_val h
  have ln (x : ℕ) : (word n x).length = width n := length_toBits _ _
  let x := word n k ++ word n m
  have lx : x.length ≤ 2*width n+1 := by simp [x,ln]; omega
  rw [machine,run_machB (shape n d),BitString.uniformList_zero,PMF.pure_map,List.take_of_length_le lx]
  let s := run (setup n d) (Function.update (inputStore (0 : Fin 42) x) 2 [])
  change PMF.pure (run post (run core s) 1) = _
  have took : x.take (width n) = word n k := by rw [← ln k]; simp [x]
  have dropped : x.drop (width n) = word n m := by rw [← ln k]; simp [x]
  have setupState : s 4 = word n n ∧ s 5 = word n (multiplier n d) ∧ s 6 = word n k ∧ s 7 = word n m ∧
      ∀ j : Fin 42, 10 ≤ j.val → s j = [] := by
    simp [s,setup,run_seq,run_emitW,run_moveN (o := (6 : Fin 42)) (x := 0) (by decide),
      run_moveN (o := (7 : Fin 42)) (x := 0) (by decide),inputStore,took,dropped,
      List.take_of_length_le (ln m).le,Function.update_apply]
    intro j hj
    obtain ⟨h0,h2,h4,h5,h6,h7⟩ := (show ∀ j : Fin 42, 10 ≤ j.val →
      j ≠ 0 ∧ j ≠ 2 ∧ j ≠ 4 ∧ j ≠ 5 ∧ j ≠ 6 ∧ j ≠ 7 by decide) j hj
    simp [h0,h2,h4,h5,h6,h7]
  obtain ⟨h4,h5,h6,h7,blank⟩ := setupState
  have ne : word n n ≠ [] := by intro eq; have l := congrArg List.length eq; simp [ln,width] at l
  have hmul := ModArith.run_map_mulModP (u := mulRegs) (by decide) s
    (fun j hj => blank _ ((show ∀ j : Fin 20, 4 ≤ j.val → 10 ≤ (mulRegs j).val by decide) _ hj))
    (by change (s 6).length = (s 4).length; rw [h6,h4,ln,ln])
    (by change s 4 ≠ []; rwa [h4])
    (by change val (s 6) < val (s 4); rw [h6,h4,vv k (hk.trans he),vv n he]; exact hk)
    (by change 2*val (s 4) ≤ 2^(s 4).length; rwa [h4,vv n he,ln])
  let z := k*multiplier n d % n
  have hz : z < n := Nat.mod_lt _ hn
  have run1 : run (map mulRegs ModArith.mulModP) s = Function.update s 8 (word n z) := by
    rw [hmul]; change Function.update s 8 (ModArith.mulModW (s 4) (s 6) (s 5)) = _
    rw [ModArith.mulModW,h4,h5,h6,ln,vv n he,vv k (hk.trans he),vv _ (mult.trans he)]
    rfl
  let t := Function.update s (8 : Fin 42) (word n z)
  have a : t 8 = word n z := by simp [t]
  have b : t 7 = word n m := by simp [t,h7]
  have c : t 4 = word n n := by simp [t,h4]
  have add := ModArith.run_map_addModP (u := addRegs) (by decide) t
    (fun j hj => by
      have hj' := (show ∀ j : Fin 13, 4 ≤ j.val → 10 ≤ (addRegs j).val by decide) _ hj
      have hn' : addRegs j ≠ 8 := by intro e; rw [e] at hj'; contradiction
      simpa [t,hn'] using blank _ hj')
    (by change (t 8).length = (t 4).length; rw [a,c,ln,ln])
    (by change (t 7).length = (t 4).length; rw [b,c,ln,ln])
    (by change t 4 ≠ []; rwa [c])
    (by change val (t 8) < val (t 4); rw [a,c,vv _ (hz.trans he),vv n he]; exact hz)
    (by change val (t 7) < val (t 4); rw [b,c,vv _ (hm.trans he),vv n he]; exact hm)
    (by change 2*val (t 4) ≤ 2^(t 4).length; rwa [c,vv n he,ln])
  rw [core,run_seq,run1,add]
  change PMF.pure (ModArith.addModW (t 4) (t 8) (t 7)) = _
  rw [ModArith.addModW,a,b,c,ln,vv _ (hz.trans he),vv _ (hm.trans he),vv n he]
  simp only [z,Nat.mod_add_mod]; rfl

theorem cost (n : ℕ) (d : Bool) : (machine n d).cost ≤
    (8018*20^4+1038*3^42*63000^2)*(width n+1)^4 := by
  let X := width n+1
  have hc : core.size ≤ 62000 := by simp only [core,Prog.size,Prog.size_map,
    (ModArith.bounds_mulModP 0).2.2,(ModArith.bounds_addModP 0).2.2]; decide
  have hs : pcount (setup n d) ≤ 8*X := by simp [setup,pcount,pcount_emitW,DLHashMach.pcount_moveN'',word,X]; omega
  have hx : 1 ≤ X := by simp [X]
  have h := mach_cost_le (shape n d) hc (2*width n) (20*X) (63000*X) (by dsimp [X] at *; omega)
    (by dsimp [X] at *; omega)
  change (machine n d).cost ≤ _ at h
  calc
    _ ≤ _ := h
    _ = 8018*20^4*X^4+1038*3^42*63000^2*X^2 := by ring
    _ ≤ 8018*20^4*X^4+1038*3^42*63000^2*X^4 := by gcongr <;> first | exact hx | decide
    _ = _ := by rw [Nat.add_mul]

end Foundations.AdditivePad
