import Definitions.Def_Foundations_Yao_ClearWires

/-! Computing the complete framed wire-value stream directly from an honest
circuit encoding and the selected challenge input. -/
namespace Foundations.Yao.ClearMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM Garbling GlueP ElGamalM GGMHM

def push (b : Bool) := NumberKit.emitW (8 : Fin 42) (frame [b])
def readBit : Prog 42 := .ifBit 2 (push true) (push false) ⨾ .prim (.tail 2)
def readInput (n : ℕ) := iter (0 : Fin 42) readBit n

theorem run_input (xs : List Bool) (s : Store 42) (h : s 2 = xs) :
    run (readInput xs.length) s = Function.update (Function.update s 2 []) 8 (s 8 ++ ClearWires.bank xs) := by
  induction xs generalizing s with
  | nil =>
    have he : Function.update s 2 [] = s := by rw [← h,Function.update_eq_self]
    simp [readInput,iter,ClearWires.bank,Prog.encodeTuple_nil,he,Function.update_eq_self]
  | cons x xs ih =>
    let v := Function.update (Function.update s (8 : Fin 42) (s 8 ++ frame [x])) 2 xs
    have hv : run readBit s = v := by
      cases x <;> simp [readBit,push,run_ifBit,h,run_seq,run_prim,Prim.apply,NumberKit.run_emitW,v]
    change run (readBit ⨾ readInput xs.length) s = _
    rw [run_seq,hv,ih v (by simp [v])]
    funext i
    by_cases h2 : i=2 <;> by_cases h8 : i=8 <;> simp_all [v,ClearWires.bank,Prog.encodeTuple_cons,List.append_assoc]

def core (p : Params) : Prog 42 :=
  rdL 3 12 (circuitBound p+1) [1,11] ⨾ push true ⨾ readInput p.inputs ⨾
    ClearWires.steps (nW p) p.gates ⨾ .prim (.copy 41 8)
def bound (p : Params) := circuitBound p + p.inputs+1
noncomputable def machine (p : Params) := parseM [3,2] (core p) (bound p+1) (2*bound p+2)

theorem cert (p : Params) : (core p).LoopFree ∧ (core p).CoinFree := by
  have h₀ := NumberKit.coinFree_emitW (8 : Fin 42) (frame [false])
  have h₁ := NumberKit.coinFree_emitW (8 : Fin 42) (frame [true])
  have hl : readBit.LoopFree := ⟨⟨DHM.lf_emitW ..,DHM.lf_emitW ..⟩,trivial⟩
  have hc : readBit.CoinFree := by simp_all [readBit,push,Prog.CoinFree,coinFreeB]
  have hb := coinFree_iter (0 : Fin 42) readBit hc p.inputs
  have hs := coinFree_iter (0 : Fin 42) (ClearWires.push 1 (nW p)) (ClearWires.cf_push _) p.gates
  have hr := cf_rdL (3 : Fin 42) 12 (circuitBound p+1) [1,11]
  exact ⟨⟨lf_rdL ..,DHM.lf_emitW ..,loopFree_iter _ _ hl _,loopFree_iter _ _ (ClearWires.lf_push _) _,trivial⟩,
    by simp_all [core,push,readInput,ClearWires.steps,Prog.CoinFree,coinFreeB]⟩

theorem run_machine (p : Params) (f : Circuit) (x : List Bool) (hf : IsCircuit p f) (hx : IsInput p x) :
    (machine p).run (encodeTuple [encCircuit f,x]) = PMF.pure (ClearWires.bank (f.wires x)) := by
  have hc := encCircuit_le f hf
  change x.length = p.inputs at hx
  let gs := encGates f.gates
  let os := encodeTuple (f.outs.map unary)
  have hcir : encCircuit f = encodeTuple [gs,os] := rfl
  have ht := hc
  rw [hcir,PRFMAC.length_two] at ht
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (cert p).1 (cert p).2 _ _ _ rfl
    (by intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl <;> unfold bound <;> omega)
    (by rw [PRFMAC.length_two];unfold bound;omega)]
  let s : Store 42 := ld [3,2] [encCircuit f,x]
  let u := Function.update (updApp s [1,11] [gs,os]) (3 : Fin 42) []
  have hr : run (rdL 3 12 (circuitBound p+1) [1,11]) s = u := by
    apply run_rdL (by decide) _ _ _ [] s rfl (by decide) (by decide)
    · intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw; rcases hw with rfl|rfl <;> omega
    · simp [s,ld,updApp,hcir]
    · simp [s,ld,updApp]
  let v := Function.update u (8 : Fin 42) (frame [true])
  have hp : run (push true) u = v := by simp [push,v,u,s,NumberKit.run_emitW,updApp,ld]
  let z := Function.update (Function.update v (2 : Fin 42) []) 8 (frame [true]++ClearWires.bank x)
  have hi : run (readInput p.inputs) v = z := by rw [← hx,run_input _ _ (by simp [v,u,s,updApp,ld])];simp [z,v]
  change PMF.pure (run (core p) s 41) = _
  rw [core,run_seq,hr,run_seq,hp,run_seq,hi,run_seq,run_prim]
  simp only [Prim.apply,Function.update_self]
  rw [← hf.1]
  exact congrArg PMF.pure (ClearWires.run_steps p.inputs (nW p) f.gates (true::x) 0 z
    (fun g hg => ⟨(hf.2.1 g hg).1.le,(hf.2.1 g hg).2.le⟩) (by simp [hx]) (by simp)
    (by simp [z,ClearWires.bank,Prog.encodeTuple_cons]) (by simp [z,v,u,s,gs,updApp,ld])
    (by simp [ClearWires.clean,z,v,u,s,updApp,ld]) true)

theorem cost_machine (p : Params) : (machine p).cost ≤ KM*(2*bound p+2+2*(8*(bound p+1)+2)+
    (2*(8*(circuitBound p+1)+2)+1+4+(p.inputs*10+1)+
    (p.gates*((8*(3*nW p+2)+2)+(8*(nW p+1)+2)+2*(nW p*(2*1+5)+3*1+8)+7+14)+1)+1)+2)^2 := by
  apply (cost_parseM_le _ (cert p).1 ..).trans
  apply le_of_eq
  simp only [core,readInput,readBit,push,pcount,ClearWires.count_steps,pcount_iter,pcount_rdL,DHM.pcount_emitW,
    Turing.MultiTapeTM.length_frame,List.length_cons,List.length_nil]
  ring

end Foundations.Yao.ClearMachine
