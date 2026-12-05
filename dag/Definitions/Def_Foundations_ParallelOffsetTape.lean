import Definitions.Def_Foundations_ParallelMaskPrime
import Definitions.Def_Foundations_ModArith

/-! # Native modular multiply-add for PMAC0 position masks
The modulus, position, secret multiplier and message block are runtime operands. -/
namespace Foundations.ParallelOffsetTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo ModArith
def mulPorts (i : Fin 20) : Fin 21 := i.castSucc
def addPorts : Fin 13 → Fin 21 := ![1,0,20,3,4,5,6,7,8,9,10,11,12]
def program : Prog 21 := map mulPorts mulModP ⨾ map addPorts addModP
theorem run (s : Store 21) (clean : ∀ i : Fin 21,4 ≤ i.val → i.val<20 → s i=[])
    (hi : (s 1).length=(s 3).length) (hx : (s 20).length=(s 3).length)
    (width : s 3≠[]) (ix : val (s 1)<val (s 3)) (block : val (s 20)<val (s 3))
    (room : 2*val (s 3)≤2^(s 3).length) :
    program.run s 1=toBits (s 3).length ((val (s 20)+val (s 1)*val (s 2))%val (s 3)) := by
  let a := mulModW (s 3) (s 1) (s 2)
  let v := Function.update s (0:Fin 21) a
  have mul : (map mulPorts mulModP).run s=v := run_map_mulModP (by decide)
    s (fun i h => clean _ h i.isLt) hi width ix room
  have clear (i : Fin 13) (h : 4 ≤ i.val) : v (addPorts i)=[] := by
    have same : ∀ i : Fin 13,4 ≤ i.val → (addPorts i).val=i.val := by decide
    have pos := same i h
    have ne : addPorts i≠0 := fun he => by rw [he] at pos;change 0=i.val at pos;omega
    rw [show v (addPorts i)=s (addPorts i) from Function.update_of_ne ne ..]
    exact clean _ (by omega) (by omega)
  have v1 : v (addPorts 1)=a := Function.update_self ..
  have v2 : v (addPorts 2)=s 20 := Function.update_of_ne (by decide) ..
  have v3 : v (addPorts 3)=s 3 := Function.update_of_ne (by decide) ..
  have av := val_mulModW (s 1) (s 2) (Nat.ne_of_gt (Nat.zero_lt_of_lt ix))
  change val a=_ at av
  rw [program,run_seq,mul,run_map_addModP (show Function.Injective addPorts by decide) v clear
    (by rw [v1,v3];exact length_mulModW ..) (by simpa only [v2,v3] using hx)
    (by rwa [v3]) (by rw [v1,v3,av];exact Nat.mod_lt _ (Nat.zero_lt_of_lt ix)) (by rwa [v2,v3]) (by rwa [v3])]
  change addModW (v (addPorts 3)) (v (addPorts 1)) (v (addPorts 2))=_
  rw [v1,v2,v3,addModW,av,Nat.mod_add_mod,Nat.add_comm]
theorem bounds (L : ℕ) : program.timeBound L ≤ 757*(L+1)^3+349*(L+1)^2 ∧ program.size=12445 := by
  constructor
  · simp only [program,timeBound,timeBound_map,lenBound_map,(bounds_mulModP L).1]
    exact Nat.add_le_add (bounds_mulModP L).2.1 (bounds_addModP L).2.1
  · simp [program,size,size_map,(bounds_mulModP 0).2.2,(bounds_addModP 0).2.2]
end Foundations.ParallelOffsetTape
