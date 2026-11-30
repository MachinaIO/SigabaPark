import Definitions.Def_Foundations_ThresholdSigningJobs
import Definitions.Def_Foundations_ThresholdOracleBatch

/-! # Splicing the ordinary challenger's reply between the local server results -/
namespace Foundations.ThresholdSplice
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM ElGamalM GGMHM GlueP
open GenericThresholdSig (Word)
variable {ι τ : Type} [DecidableEq ι]

theorem seq_append (a b : List (PMF Word)) :
    Threshold.seqPMF (a++b)=(Threshold.seqPMF a).bind (fun xs => (Threshold.seqPMF b).map (xs++·)) := by
  induction a with
  | nil => simp [Threshold.seqPMF,PMF.pure_bind];exact (PMF.map_id _).symm
  | cons x xs ih =>
    simp only [List.cons_append,Threshold.seqPMF,List.foldr_cons,PMF.bind_bind,PMF.bind_map,PMF.map_bind,PMF.map_comp] at *
    rw [ih]
    simp [PMF.map_bind,PMF.map_comp,Function.comp_def]

theorem exchange (l r : List ι) (j : ι) (hl : j ∉ l) (hr : j ∉ r) (host : PMF (Word × τ))
    (draw : ι → PMF Word) :
    ThresholdOracleBatch.exchange (l++j::r) j host draw =
      host.bind (fun a => (Threshold.seqPMF ((l++r).map draw)).map
        (fun xs => (xs.take l.length++a.1::xs.drop l.length,a.2))) := by
  unfold ThresholdOracleBatch.exchange
  apply congrArg
  funext a
  have pre := ThresholdOracleBatch.absent l j (PMF.pure a.1) draw hl
  have post := ThresholdOracleBatch.absent r j (PMF.pure a.1) draw hr
  unfold ThresholdOracleBatch.batch at *
  rw [List.map_append,seq_append,pre,List.map_cons]
  rw [List.map_append,seq_append]
  simp only [ite_true,Threshold.seqPMF,List.foldr_cons,PMF.pure_bind] at post ⊢
  rw [post,PMF.map_bind,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro xs hx
  have len := (GenericThresholdDec.seq_get _ _ hx).1
  simp only [List.length_map] at len
  simp [PMF.map_comp,Function.comp_def,←len]

def row (B : ℕ) : Prog 42 := rdN 3 2 39 (B+1) ⨾ frmN 41 3 B
def rows (B : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 0
  | n+1 => row B ⨾ rows B n

def state (s : Store 42) (xs acc : Word) := Function.update (Function.update s 2 xs) 41 acc

theorem rows_run (B : ℕ) (xs : List Word) (tail acc : Word) (s : Store 42) (h3 : s 3=[]) (h39 : s 39=[])
    (h : ∀ x ∈ xs,x.length≤B) :
    run (rows B xs.length) (state s (encodeTuple xs++tail) acc)=state s tail (acc++encodeTuple xs) := by
  induction xs generalizing acc with
  | nil => simp [rows,run_nop,encodeTuple_nil]
  | cons x xs ih =>
    have hw := h x (by simp)
    simp only [List.length_cons,rows,run_seq,row,encodeTuple_cons,List.append_assoc]
    rw [run_rdN (o:=3) (x:=2) (d:=39) (by decide) (by decide) (by decide) x (encodeTuple xs++tail) _ _
      (by simp [state]) (by simp [state,h39]) (by omega),
      run_frmN (by decide : (41:Fin 42)≠3) _ _ (by simpa [state,h3] using hw)]
    have eqn : ∀ w z : Word,
        Function.update (Function.update (Function.update (Function.update
          (state s (frame x++w) z) 3 (s 3++x)) 2 w) 41 (z++frame x)) 3 [] = state s w (z++frame x) := by
      intro w z;funext i;by_cases i=2 <;> by_cases i=3 <;> by_cases i=41 <;>
        simp_all [state,Function.update_apply]
    simp only [state,Function.update_self,Function.update_of_ne (by decide : (3:Fin 42)≠41),
      Function.update_of_ne (by decide : (3:Fin 42)≠2),Function.update_of_ne (by decide : (41:Fin 42)≠2),
      Function.update_of_ne (by decide : (41:Fin 42)≠3),h3,List.nil_append] at eqn ⊢
    rw [eqn]
    change (rows B xs.length).run (state s (encodeTuple xs++tail) (acc++frame x)) = _
    rw [ih _ (fun z hz => h z (by simp [hz]))]
    simp [List.append_assoc,state]

def insertP (N B j : ℕ) : Prog 42 := rdN 1 0 39 (N+1) ⨾ rdN 2 0 39 (N+1) ⨾
  rows B j ⨾ frmN 41 1 B ⨾ mvL 41 2 N

noncomputable def insertM (N B j : ℕ) := boundedM (insertP N B j) N

theorem row_shape (B j : ℕ) : (rows B j).LoopFree ∧ (rows B j).CoinFree := by
  have a := cf_rdN (3:Fin 42) 2 39 (B+1)
  have b := cf_frmN (41:Fin 42) 3 B
  induction j with
  | zero => exact ⟨trivial,rfl⟩
  | succ j ih =>
    constructor
    · simp [rows,row,LoopFree,lf_rdN,lf_frmN,ih.1]
    · have c := ih.2
      simp only [CoinFree] at *
      simp [rows,row,coinFreeB, *]

theorem shape (N B j : ℕ) : (insertP N B j).LoopFree ∧ (insertP N B j).CoinFree := by
  obtain ⟨lf,cf⟩ := row_shape B j
  have a := cf_rdN (1:Fin 42) 0 39 (N+1)
  have b := cf_rdN (2:Fin 42) 0 39 (N+1)
  have c := cf_frmN (41:Fin 42) 1 B
  have d := cf_mvL (41:Fin 42) 2 N
  constructor
  · simp [insertP,LoopFree,lf_rdN,lf_frmN,lf_mvL,lf]
  · simp only [CoinFree] at *
    simp [insertP,coinFreeB, *]

theorem insert_run (N B : ℕ) (l r : List Word) (a : Word) (hal : a.length≤B)
    (hw : ∀ x ∈ l,x.length≤B) (hi : (encodeTuple [a,encodeTuple (l++r)]).length≤N) :
    (insertM N B l.length).run (encodeTuple [a,encodeTuple (l++r)]) = PMF.pure (encodeTuple (l++a::r)) := by
  let v := encodeTuple (l++r)
  have len : 2*a.length+2*v.length+2≤N := by change (encodeTuple [a,v]).length≤N at hi;simp [GGM.length_encodeTuple'] at hi;omega
  have suff : (encodeTuple r).length≤N := by simp only [v,encodeTuple_append',List.length_append] at len;omega
  let q := encodeTuple [a,v]
  have raw : q=frame a++frame v := by simp [q,encodeTuple_cons,encodeTuple_nil]
  rw [insertM,run_boundedM _ (shape ..).1 (shape ..).2,List.take_of_length_le (by omega)]
  change PMF.pure (run (insertP N B l.length) (inputStore 0 q) 41)=_
  simp only [insertP,run_seq]
  rw [run_rdN (o:=1) (x:=0) (d:=39) (by decide) (by decide) (by decide) a (frame v) _ _
    (by simpa [inputStore] using raw) (by simp [inputStore]) (by omega),
    run_rdN (o:=2) (x:=0) (d:=39) (by decide) (by decide) (by decide) v [] _ _
    (by simp [inputStore]) (by simp [inputStore]) (by omega)]
  let s := Function.update (inputStore (0:Fin 42) []) 1 a
  simp only [inputStore,Function.update_self,Function.update_of_ne (by decide : (2:Fin 42)≠0),
    Function.update_of_ne (by decide : (2:Fin 42)≠1),Function.update_of_ne (by decide : (1:Fin 42)≠0),List.nil_append]
  have initial : Function.update (Function.update (Function.update (Function.update (inputStore (0:Fin 42) q)
      1 a) 0 (frame v)) 2 v) 0 [] = state s (encodeTuple l++encodeTuple r) [] := by
    funext i
    by_cases i=0 <;> by_cases i=1 <;> by_cases i=2 <;> by_cases i=41 <;>
      simp_all [s,v,state,inputStore,Function.update_apply,encodeTuple_append']
  simp only [inputStore] at initial
  rw [initial,rows_run _ _ _ _ _ (by simp [s,inputStore]) (by simp [s,inputStore]) hw,
    run_frmN (by decide) _ _ (by simpa [state,s] using hal),run_mvL (by decide)]
  simp [state,s,encodeTuple_append',encodeTuple_cons,List.take_of_length_le suff,List.append_assoc]

theorem insert_cost (N B j : ℕ) : (insertM N B j).cost≤
    (KM+6*3^42*65*241)*(40*(N+B+1)+(j+1)*(20*B+30))^2 := by
  have ct (k : ℕ) : (rows B k).pcount ≤ k*(20*B+30)+1 := by
    induction k with
    | zero => simp [rows,Prog.nop,pcount]
    | succ k ih => simp [rows,row,pcount,pcount_rdN,pcount_frmN,Nat.add_mul];omega
  apply (cost_boundedM_le _ (shape ..).1 N).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have := ct j
  simp [insertP,pcount,pcount_rdN,pcount_frmN,pcount_mvL,Nat.add_mul];omega

end Foundations.ThresholdSplice
