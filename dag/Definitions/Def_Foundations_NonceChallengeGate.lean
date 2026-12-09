import Definitions.Def_Foundations_NonceRouteMachine
import Definitions.Def_Foundations_NonceQueryAdmission
import Definitions.Def_Foundations_NonceRouteCost

namespace Foundations.NonceChallengeGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM

def capacity (p : NonceCipher.Params) (T : ℕ) := T*(2*p.nonceLen+1)
def inputCap (p : NonceCipher.Params) (T : ℕ) := 2*(capacity p T+T)+2

def reset : Prog 6 := .prim (.clear 1) ⨾ .prim (.clear 3) ⨾ .prim (.clear 4) ⨾ .prim (.clear 5)
def core (p : NonceCipher.Params) (T : ℕ) : Prog 6 :=
  .prim (.copy 3 2) ⨾ RejectionAdmission.room (p.nonceLen+1) T ⨾
    .ifBit 4 (reset ⨾ NonceQueryAdmission.check p T) (Prog.nop 4)
def program (p : NonceCipher.Params) (T : ℕ) : Prog 6 :=
  rdN 2 0 5 (capacity p T+1) ⨾ rdN 1 0 5 (T+1) ⨾ .prim (.copy 0 1) ⨾ core p T

open Classical in
theorem core_law (p : NonceCipher.Params) (T : ℕ) (q : List Bool) (cs : List (List Bool)) (s : Store 6)
    (h0 : s 0=q) (h2 : s 2=encodeTuple cs) (h5 : s 5=[]) (hn : ∀ w∈cs,w.length=p.nonceLen) :
    (core p T).run s 4=if cs.length<T ∧ NonceQueryAdmission.approved p q cs then [true] else [] := by
  classical
  let v := (Prim.copy 3 2).apply s
  let z := (RejectionAdmission.room (p.nonceLen+1) T).run v
  have hh := RejectionAdmission.room_result (p.nonceLen+1) T cs v (by simp [v,Prim.apply,h2])
    (by simp [v,Prim.apply,h5]) (by intro w hw;rw [hn w hw];omega)
  change z 4 = _ at hh
  have keep (i : Fin 6) (hi : i=0 ∨ i=2) : z i=v i :=
    run_eq_of_preserves _ (RejectionAdmission.room_cf ..) (RejectionAdmission.room_pres _ _ _ hi) v
  have eq : reset.run z=Inline.layout (m:=3) q [] (encodeTuple cs) := by
    funext i
    fin_cases i <;> simp [reset,run_seq,run_prim,Prim.apply,Inline.layout,Function.update_apply,
      keep 0 (Or.inl rfl),keep 2 (Or.inr rfl),v,h0,h2]
  change (if hd (z 4) then (NonceQueryAdmission.check p T).run (reset.run z) else (Prog.nop 4).run z) 4=_
  by_cases room : cs.length<T
  · simp only [hh,room,ite_true,hd,List.headD_cons,true_and,eq]
    exact NonceQueryAdmission.law p T q cs room.le hn
  · simp [hh,room,hd,run_nop]

theorem shape (p : NonceCipher.Params) (T : ℕ) : (program p T).LoopFree ∧ (program p T).CoinFree := by
  obtain ⟨a,b⟩ := NonceQueryAdmission.flags p T 0
  have hl := a.2
  have hc := (Bool.and_eq_true_iff.mp b).2
  exact ⟨⟨lf_rdN ..,lf_rdN ..,trivial,trivial,RejectionAdmission.room_lf ..,⟨⟨trivial,trivial,trivial,trivial⟩,hl⟩,trivial⟩,
    by simp only [program,core,reset,CoinFree,coinFreeB,Bool.and_eq_true_iff]
       exact ⟨cf_rdN ..,cf_rdN ..,trivial,trivial,RejectionAdmission.room_cf ..,⟨⟨trivial,trivial,trivial,trivial⟩,hc⟩,rfl⟩⟩

noncomputable def machine (p : NonceCipher.Params) (T : ℕ) :=
  let P := program p T
  Kit.machineC (.prog P) 0 4 (XProg.totalTimeT (.prog P) 0 4 (inputCap p T))

open Classical in
theorem law (p : NonceCipher.Params) (T : ℕ) (cs : List (List Bool)) (q : List Bool)
    (hq : q.length≤T) (ht : cs.length≤T) (hn : ∀ w∈cs,w.length=p.nonceLen) :
    (machine p T).run (encodeTuple [encodeTuple cs,q]) =
      PMF.pure (if cs.length<T ∧ NonceQueryAdmission.approved p q cs then [true] else []) := by
  have hs : (encodeTuple cs).length≤capacity p T := (NonceRouteMachine.storage _ _ hn).le.trans (Nat.mul_le_mul_right _ ht)
  rw [machine,Kit.run_machineC (.prog (program p T)) (wf_of_lf _ (shape p T).1) 0 4 le_rfl _
    (by simp [encodeTuple_cons,encodeTuple_nil,inputCap,length_frame];omega),
    Kit.law_eq_run_flat_of_coinFree (.prog (program p T)) (shape p T).2,PMF.pure_map]
  apply congrArg PMF.pure
  change (program p T).run _ 4=_
  simp only [program,run_seq]
  rw [run_rdN (o:=2) (x:=0) (d:=5) (by decide) (by decide) (by decide) (encodeTuple cs) (encodeTuple [q]) _ _
    (by simp [inputStore,encodeTuple_cons]) (by simp [inputStore]) (by omega)]
  rw [run_rdN (o:=1) (x:=0) (d:=5) (by decide) (by decide) (by decide) q [] _ _
    (by simp [encodeTuple_cons,encodeTuple_nil]) (by simp [inputStore]) (by omega)]
  apply core_law <;> simp_all [run_prim,Prim.apply,inputStore]

def count (p : NonceCipher.Params) (T : ℕ) := NonceQueryAdmission.blockCount p T 0+
  16*(capacity p T+T+2)+T*(8*(p.nonceLen+1)+6)+64

theorem counts (p : NonceCipher.Params) (T : ℕ) : (program p T).pcount≤count p T := by
  have h := NonceQueryAdmission.counts p T 0
  have r := RejectionCPA.room_count T (p.nonceLen+1)
  simp only [NonceQueryAdmission.code,NonceQueryAdmission.load,program,core,reset,count,pcount,pcount_rdN,Prog.nop] at *
  omega

def budget (p : NonceCipher.Params) (T : ℕ) := (9+6*3^6*64*240)*(inputCap p T+count p T+1)^2

theorem cost (p : NonceCipher.Params) (T : ℕ) : (machine p T).cost ≤ budget p T := by
  let B := inputCap p T
  let P := program p T
  have lf := (shape p T).1
  let c := P.pcount
  have hT := Kit.totalTimeT_le (p := .prog P) (n := B) (T := c*(2*(B+c)+5)) (M' := B+c)
    (Kit.xubp_prog (fun ℓ hℓ => ⟨Prog.timeBoundT_le_pcount P lf ℓ hℓ,Prog.lenBoundT_le_pcount P lf ℓ hℓ⟩)) 0 4
  have hs : P.size ≤ 60*c := DHM.size_le_of_loopFree lf
  have hz := GGMRoutine.size_le_self'' (P.size+4)
  let X := B+count p T+1
  have hh : c ≤ count p T := counts ..
  have ht : XProg.totalTimeT (.prog P) 0 4 B ≤ 9*X^2 := by
    have a : c*(2*(B+c)+5) ≤ X*(5*X) := Nat.mul_le_mul (by unfold X;omega) (by unfold X;omega)
    have g : 1 ≤ X := by unfold X;omega
    have e : X*(5*X)=5*X^2 := by ring
    have f : X ≤ X^2 := by nlinarith
    have sz : B+c+1 ≤ X := by unfold X;omega
    omega
  have h1 : P.size+4 ≤ 64*X := by unfold X;omega
  have h2 : 4+4*6+(P.size+4).size ≤ 240*X := by unfold X;omega
  rw [machine,Kit.cost_machineC]
  change XProg.totalTimeT (.prog P) 0 4 B + 6*(P.size+4)*3^6*3^0*Machine.entryBits 6 (P.size+4) 0 ≤ _
  unfold Machine.entryBits
  simp only [pow_zero,mul_one,mul_zero,add_zero,Nat.size_zero]
  change _ ≤ (9+6*3^6*64*240)*X^2
  have hh' := Nat.mul_le_mul h1 h2
  nlinarith

end Foundations.NonceChallengeGate
