import Definitions.Def_Foundations_ThresholdDecReplace

/-! # Overwriting the embedded server's response in an encoded ciphertext vector -/
namespace Foundations.ThresholdReplaceMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GGMHM GlueP
open GenericThresholdSig (Word)
open ThresholdSplice (rows state)

def code (B j : ℕ) : Prog 42 := rows B j ⨾ rdN 3 2 39 (B+1) ⨾ frmN 41 1 B ⨾ mvL 41 2 B

theorem shape (B j : ℕ) : (code B j).LoopFree ∧ (code B j).CoinFree := by
  obtain ⟨lf,cf⟩ := ThresholdSplice.row_shape B j
  have a := cf_rdN (3:Fin 42) 2 39 (B+1)
  have b := cf_frmN (41:Fin 42) 1 B
  have c := cf_mvL (41:Fin 42) 2 B
  constructor
  · simp [code,LoopFree,lf,lf_rdN,lf_frmN,lf_mvL]
  · simp only [CoinFree] at *
    simp [code,coinFreeB, *]

noncomputable def machine (B j : ℕ) := parseM [1,2] (code B j) (B+1) (4*B+2)

theorem law (B : ℕ) (l r : List Word) (old a : Word) (ha : a.length≤B)
    (hv : (encodeTuple (l++old::r)).length≤B) :
    (machine B l.length).run (encodeTuple [a,encodeTuple (l++old::r)])=PMF.pure (encodeTuple (l++a::r)) := by
  let v := encodeTuple (l++old::r)
  have size : (encodeTuple l).length + (2*old.length+1) + (encodeTuple r).length ≤ B := by
    simpa [encodeTuple_append',encodeTuple_cons,MultiTapeTM.length_frame,Nat.add_assoc] using hv
  have lens : ∀ x ∈ l,x.length≤B := by
    intro x hx
    obtain ⟨l₁,l₂,e⟩ := List.mem_iff_append.mp hx
    rw [e,encodeTuple_append',encodeTuple_cons] at size
    simp only [List.length_append,MultiTapeTM.length_frame] at size
    omega
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro x hx;simp at hx;rcases hx with rfl|rfl <;> omega)
    (by simp only [encodeTuple_cons,List.length_append,MultiTapeTM.length_frame,encodeTuple_nil,List.length_nil];omega)]
  let s : Store 42 := ld [1] [a]
  have h : ld [1,2] [a,v]=state s (encodeTuple l++(frame old++encodeTuple r)) [] := by
    funext i;by_cases i=1 <;> by_cases i=2 <;> by_cases i=41 <;>
      simp_all [s,v,state,ld,updApp,Function.update_apply,encodeTuple_append',encodeTuple_cons,List.append_assoc]
  change PMF.pure ((code B l.length).run (ld [1,2] [a,v]) 41)=_
  rw [h]
  simp only [code,run_seq]
  rw [ThresholdSplice.rows_run B l _ [] s (by simp [s,ld,updApp]) (by simp [s,ld,updApp]) lens]
  rw [run_rdN (o:=3) (x:=2) (d:=39) (by decide) (by decide) (by decide) old (encodeTuple r) _ _
      (by simp [state]) (by simp [state,s,ld,updApp]) (by omega),
    run_frmN (by decide : (41:Fin 42)≠1) _ _ (by simpa [state,s,ld,updApp] using ha),
    run_mvL (by decide)]
  simp [state,s,ld,updApp,clrL,List.take_of_length_le (by omega : (encodeTuple r).length≤B),
    encodeTuple_append',encodeTuple_cons,List.append_assoc]

theorem cost (B j : ℕ) : (machine B j).cost ≤ KM*(100*(B+1)+(j+1)*(20*B+30))^2 := by
  have ct (k : ℕ) : (rows B k).pcount≤k*(20*B+30)+1 := by
    induction k with
    | zero => simp [rows,Prog.nop,pcount]
    | succ k ih => simp [rows,ThresholdSplice.row,pcount,pcount_rdN,pcount_frmN,Nat.add_mul];omega
  apply (cost_parseM_le [1,2] (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have := ct j
  simp [code,pcount,pcount_rdN,pcount_frmN,pcount_mvL,Nat.add_mul];omega

end Foundations.ThresholdReplaceMachine
