import Definitions.Def_Foundations_Impl_GenericThresholdSig_IndexTape
import Definitions.Def_Foundations_HashSign_SParse

/-! # Canonicalize the list of candidate signature shares

Read exactly t candidate frames, trim each recovered word to the fixed signature
bound and re-encode the result. Equality with the original encoding checks
trailing data, missing frames, malformed frames, and oversized shares together.
-/
namespace Foundations.GenericThresholdSig.ShareTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP EtMR GGMHM

def parts (b : ℕ) : ℕ → Word → List Word
  | 0,_ => []
  | t+1,x => (unframe x).take b :: parts b t (dropFrame x)

theorem parts_len (b t : ℕ) (x : Word) : (parts b t x).length = t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp [parts,ih]

theorem parts_width (b t : ℕ) (x : Word) : ∀ w ∈ parts b t x, w.length ≤ b := by
  induction t generalizing x with
  | zero => simp [parts]
  | succ t ih =>
    intro w hw; simp only [parts,List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact List.length_take_le ..
    · exact ih _ _ hw

theorem parts_valid (b : ℕ) (ws : List Word) (h : ∀ w ∈ ws, w.length ≤ b) :
    parts b ws.length (encodeTuple ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp [parts,encodeTuple_cons,List.take_of_length_le (h w (by simp)),
      ih (fun z hz => h z (by simp [hz]))]

def step (N b : ℕ) : Prog 42 :=
  rdN 31 30 39 (N+1) ⨾ mvL 32 31 b ⨾ frmN 33 32 b ⨾ .prim (.clear 31)

def code (N b : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 30
  | t+1 => step N b ⨾ code N b t

def state (s : Store 42) (x acc : Word) := Function.update (Function.update s 30 x) 33 acc

theorem step_run (N b : ℕ) (s : Store 42) (x acc : Word) (hx : x.length ≤ N)
    (h31 : s 31 = []) (h32 : s 32 = []) (h39 : s 39 = []) :
    run (step N b) (state s x acc) = state s (dropFrame x) (acc ++ frame ((unframe x).take b)) := by
  rw [step,run_seq,HashSignS.run_rdN_gen (by decide) (by decide) (by decide) (N+1) _
    (by simp [state,h39]) (by simp [state]; omega),run_seq,run_mvL (by decide),
    run_seq,run_frmN (by decide) _ _ (by simp [state,h31,h32]),run_prim]
  funext j
  by_cases j=30 <;> by_cases j=31 <;> by_cases j=32 <;> by_cases j=33 <;>
    simp_all [Prim.apply,Function.update_apply,state]

def rest : ℕ → Word → Word
  | 0,x => x
  | t+1,x => rest t (dropFrame x)

theorem code_run (N b t : ℕ) (s : Store 42) (x acc : Word) (hx : x.length ≤ N)
    (h31 : s 31 = []) (h32 : s 32 = []) (h39 : s 39 = []) :
    run (code N b t) (state s x acc) = state s (rest t x) (acc ++ encodeTuple (parts b t x)) := by
  induction t generalizing x acc with
  | zero => simp [code,rest,parts,run_nop,encodeTuple_nil]
  | succ t ih => rw [code,run_seq,step_run _ _ _ _ _ hx h31 h32 h39,ih _ _ ((HashSignS.length_dropFrame_le _).trans hx)]
                 simp [rest,parts,encodeTuple_cons,List.append_assoc]

theorem shape (N b t : ℕ) : (code N b t).LoopFree ∧ (code N b t).CoinFree := by
  induction t with
  | zero => exact ⟨trivial,rfl⟩
  | succ t ih =>
    have c := SchnorrM.SchnorrImpl.cf_seq (cf_rdN (31:Fin 42) 30 39 (N+1))
      (SchnorrM.SchnorrImpl.cf_seq (cf_mvL 32 31 b) (SchnorrM.SchnorrImpl.cf_seq (cf_frmN 33 32 b) (p₂:=.prim (.clear 31)) rfl))
    exact ⟨⟨⟨lf_rdN ..,lf_mvL ..,lf_frmN ..,trivial⟩,ih.1⟩,SchnorrM.SchnorrImpl.cf_seq c ih.2⟩

theorem count_code (N b t : ℕ) : pcount (code N b t) ≤ t*(20*(N+b+1))+1 := by
  induction t with
  | zero => simp [code,Prog.nop,pcount]
  | succ t ih =>
    simp only [code,step,pcount,pcount_rdN,pcount_mvL,pcount_frmN]
    rw [Nat.succ_mul t]; omega

end Foundations.GenericThresholdSig.ShareTape
