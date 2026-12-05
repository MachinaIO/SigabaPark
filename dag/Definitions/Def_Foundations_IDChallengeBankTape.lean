import Definitions.Def_Foundations_IDNativeForkGame
import Definitions.Def_Foundations_SigmaVariablePacket
/-! # Tape handler for the normalized repeated-verifier challenge bank
Challenge words are framed on one tape. The commitment log is a second
framed stream. Exhaustion yields the all-zero challenge of the original width. -/
namespace Foundations.IDChallengeBankTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM GlueP ElGamalM GGMHM
open IDNamedFork IDNativeReplay
def answers {h : ℕ} (xs : List (C h)) := encodeTuple (xs.map List.ofFn)
def history (xs : List W) := encodeTuple xs
def core (N h : ℕ) : Prog 42 :=
  .prim (.eq 2 6 7) ⨾ .ifBit 7 (putW 8 (List.replicate h false)) (rdN 8 2 39 (N+1)) ⨾
  frmN 3 1 N ⨾ frmL 41 (3*N+1) [8,2,3]
noncomputable def machine (N h : ℕ) := parseM [1,2,3] (core N h) (N+1) (6*N+3)
theorem shape (N h : ℕ) : (core N h).LoopFree ∧ (core N h).CoinFree := by
  refine ⟨⟨trivial,⟨loopFree_putW ..,lf_rdN ..⟩,lf_frmN ..,lf_frmL ..⟩,?_⟩
  have a := coinFree_putW (8:Fin 42) (List.replicate h false)
  have b := cf_rdN (8:Fin 42) 2 39 (N+1)
  have c := cf_frmN (k:=42) 3 1 N
  have d := cf_frmL (41:Fin 42) (3*N+1) [8,2,3]
  simp only [Prog.CoinFree] at *
  simp [core,Prog.coinFreeB, *]
private theorem append (l : List W) (q : W) : history (l++[q])=history l++MultiTapeTM.frame q := by
  induction l with
  | nil => simp [history,encodeTuple_cons,encodeTuple_nil]
  | cons a l ih => simpa [history,encodeTuple_cons,List.append_assoc] using congrArg (MultiTapeTM.frame a ++ ·) ih
private theorem emit (N : ℕ) (s : Store 42) (q a r l : W) (h1 : s 1=q) (h2 : s 2=r)
    (h3 : s 3=l) (h8 : s 8=a) (h41 : s 41=[]) (hq : q.length≤N) (ha : a.length≤N)
    (hr : r.length≤N) (hl : l.length≤N) :
    run (frmN 3 1 N ⨾ frmL 41 (3*N+1) [8,2,3]) s 41=encodeTuple [a,r,l++MultiTapeTM.frame q] := by
  rw [run_seq,run_frmN (by decide) _ _ (h1 ▸ hq)]
  rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [h1,h2,h3,h8,Prog.length_frame] <;> omega)]
  simp [clrL,h1,h2,h3,h8,h41]
theorem law (N h : ℕ) (q : W) (xs : List (C h)) (log : List W)
    (hh : h≤N) (hq : q.length≤N) (hr : (answers xs).length≤N) (hl : (history log).length≤N) :
    (machine N h).run (encodeTuple [q,answers xs,history log])=
      PMF.pure (encodeTuple [List.ofFn (xs.headD (fun _ => false)),answers xs.tail,history (log++[q])]) := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _
    [q,answers xs,history log] rfl (by intro v hv;simp at hv;rcases hv with rfl|rfl|rfl <;> omega)
    (by simp [GGM.length_encodeTuple'];omega),append]
  apply congrArg PMF.pure
  cases xs with
  | nil =>
    simp only [core,run_seq,run_prim,Prim.apply,run_ifBit]
    rw [if_pos (by simp [ld,updApp,hd,answers,encodeTuple_nil]),run_putW]
    apply emit <;> simp [ld,updApp,answers,encodeTuple_nil,List.ofFn_const, *]
  | cons z rest =>
    have ar : answers (z::rest)=MultiTapeTM.frame (List.ofFn z)++answers rest := by simp [answers,encodeTuple_cons]
    have nz : answers (z::rest)≠[] := by rw [ar];simp [MultiTapeTM.frame]
    have rlen : (answers rest).length≤N := by rw [ar,List.length_append] at hr;omega
    simp only [core,run_seq,run_prim,Prim.apply,run_ifBit]
    rw [if_neg (by simp [ld,updApp,hd,nz]),HashSignS.run_rdN_gen (o:=8) (x:=2) (d:=39)
      (by decide) (by decide) (by decide) _ _ (by simp [ld,updApp]) (by simp [ld,updApp];omega)]
    apply emit <;> simp [ld,updApp,ar, *]
theorem cost (N h : ℕ) (hh : h≤N) : (machine N h).cost≤KM*(200*(N+1))^2 := by
  apply (cost_parseM_le _ (shape N h).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [core,frmL,Prog.nop,pcount,pcount_putW,pcount_rdN,pcount_frmN];omega
end Foundations.IDChallengeBankTape
