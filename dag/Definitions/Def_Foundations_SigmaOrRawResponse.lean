import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import Definitions.Def_Foundations_SigmaOrRawCount
import Definitions.Def_Foundations_Impl_EtM

/-! Validate both nested frames and the canonical unary session handle in a raw
prover-response request. A malformed word cannot retire the empty-index slot. -/
namespace Foundations.SigmaOrRawResponse
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GGMHM GlueP ElGamalM ShamirRoot Turing.MultiTapeTM
abbrev W := List Bool
def ones : ℕ → Prog 42
  | 0 => .nop 41
  | n+1 => .ifBlank 6 (.nop 41) (.ifBit 6 (.prim (.tail 6) ⨾ ones n) (.prim (.clear 41)))
theorem onesShape : ∀ n,(ones n).LoopFree ∧ (ones n).CoinFree
  | 0 => ⟨trivial,rfl⟩
  | n+1 => by
    obtain ⟨a,b⟩ := onesShape n
    exact ⟨⟨trivial,⟨trivial,a⟩,trivial⟩,by simpa [ones,Prog.nop,CoinFree,coinFreeB] using b⟩
theorem onesCount : ∀ n,(ones n).pcount≤1+5*n
  | 0 => by simp [ones,Prog.nop,pcount]
  | n+1 => by have := onesCount n;simp only [ones,Prog.nop,pcount,Nat.mul_succ];omega
theorem onesRun : ∀ n (s : Store 42),(s 6).length≤n →
    run (ones n) s 41=if s 6=unary (s 6).length then s 41 else [] := by
  intro n
  induction n with
  | zero => intro s hs; have e : s 6=[] := List.length_eq_zero_iff.mp (by omega);simp [ones,run_nop,e,unary]
  | succ n ih =>
    intro s hs
    cases e : s 6 with
    | nil => simp [ones,run_ifBlank,e,run_nop,unary]
    | cons b w =>
      rw [ones,run_ifBlank,if_neg (by simp [e]),run_ifBit]
      cases b
      · simp [e,hd,run_prim,Prim.apply,unary,List.replicate_succ]
      · rw [if_pos (show hd (s 6)=true by rw [e];rfl),run_seq]
        rw [ih _ (by simp [run_prim,Prim.apply,e];simp [e] at hs;omega)]
        simp [run_prim,Prim.apply,e,unary,List.replicate_succ]
def code (N : ℕ) : Prog 42 := .prim (.copy 4 0) ⨾ rdN 1 0 39 (N+1) ⨾ rdN 2 0 39 (N+1) ⨾
  .prim (.copy 6 1) ⨾ frmL 41 N [1,2] ⨾ .prim (.eq 41 4 5) ⨾ .ifBit 5 (ones N) (.prim (.clear 41))
theorem shape (N : ℕ) : (code N).LoopFree ∧ (code N).CoinFree := by
  refine ⟨⟨trivial,lf_rdN ..,lf_rdN ..,trivial,lf_frmL ..,trivial,(onesShape N).1,trivial⟩,?_⟩
  have h := (onesShape N).2
  simp only [code,CoinFree,coinFreeB,Bool.true_and,Bool.and_true,Bool.and_eq_true] at *
  exact ⟨cf_rdN ..,cf_rdN ..,cf_frmL ..,h⟩
def index (q : W) := unframe q
def challenge (q : W) := unframe (dropFrame q)
def valid (q : W) := encodeTuple [index q,challenge q]=q ∧ index q=unary (index q).length
instance (q : W) : Decidable (valid q) := inferInstanceAs (Decidable (_ ∧ _))
def checked (q : W) := if valid q then q else []
noncomputable def stage (N : ℕ) : Stage := ⟨pM (code N) N,_,cost_pM_le _ (shape ..).1 _⟩
theorem run (N : ℕ) (q : W) (hq : q.length≤N) : (stage N).M.run q=PMF.pure (checked q) := by
  have hu := Turing.MultiTapeTM.length_unframe_le q
  have dl := HashSignS.length_dropFrame_le q
  have hv := Turing.MultiTapeTM.length_unframe_le (dropFrame q)
  rw [stage,run_pM_law _ (shape ..).1 _ _ hq,law_eq_run_of_coinFree _ (shape ..).2,PMF.pure_map]
  simp only [code,run_seq,run_prim]
  rw [HashSignS.run_rdN_gen (o:=(1:Fin 42)) (x:=0) (d:=39) (by decide) (by decide) (by decide) _ _ (by rfl) (by simp [Prim.apply,inputStore];omega),
    HashSignS.run_rdN_gen (o:=(2:Fin 42)) (x:=0) (d:=39) (by decide) (by decide) (by decide) _ _ (by simp [Prim.apply,inputStore]) (by simp [Prim.apply,inputStore];omega)]
  rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [Prim.apply,inputStore] <;> omega),
    run_ifBit]
  simp only [Prim.apply,clrL,List.foldl_cons,List.foldl_nil,List.map_cons,List.map_nil]
  simp (config := {decide:=true}) only [inputStore,Function.update_self,Function.update_of_ne,ne_eq,
    List.nil_append,hd,List.headD_cons,decide_eq_true_eq]
  split
  next form =>
    rw [onesRun _ _ (by simp [Prim.apply,inputStore,clrL];omega)]
    simp [Prim.apply,inputStore,clrL,checked,valid,index,challenge,form]
  next bad =>
    simp [run_prim,Prim.apply,inputStore,clrL,checked,valid,index,challenge,bad]
theorem exact_decode (q : W) : valid q ↔ ∃ i c,decodeArgs 2 q=some [unary i,c] := by
  constructor
  · rintro ⟨form,idx⟩
    exact ⟨(index q).length,challenge q,by
      calc
        _ = decodeArgs 2 (encodeTuple [index q,challenge q]) := congrArg (decodeArgs 2) form.symm
        _ = some [index q,challenge q] := EtM.decodeArgs_pair ..
        _ = _ := congrArg (fun u => some [u,challenge q]) idx⟩
  · rintro ⟨i,c,H⟩
    unfold decodeArgs at H
    split at H
    next h =>
      have eq := (Classical.choose_spec h).2
      rw [Option.some.inj H] at eq
      subst q
      simp [valid,index,challenge,encodeTuple_cons,encodeTuple_nil,unary]
    · contradiction
end Foundations.SigmaOrRawResponse
