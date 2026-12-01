import Definitions.Def_Foundations_FSBatchHashTrace
import Definitions.Def_Foundations_FSCCAPublicFinish

/-! # Coupled signed ElGamal batch decryption on an ordered ROM trace
Both decryptors process the same submitted words and share every verifier
lookup, including repeated points. After the trace is sampled, decryption
can be performed on its vector of challenges without further oracle calls.
For covered in-domain accepted ciphertexts the actual retained records suffice;
the only remaining disagreement is a fresh acceptance with loss m/2^ell. -/
namespace Foundations.FSBatchTraceExecution
open Cslib SigabaNeo ROM SigmaProtocol DLog FSMixedDecrypt FSBatchHashTrace FSCCAReplayRecords FSElGamalResponse
open scoped ENNReal
abbrev CT (P : ZpParams) := FSMixedDecrypt.Cipher P
noncomputable def one (P : ZpParams) (f : CT P → Word → PMF Word) (ct : Option (CT P)) (c : Word) :=
  match ct with
  | none => PMF.pure (PKE.encResult none)
  | some a => if checks P ((Schnorr.rel P).encY a.v) a.t c a.z then f a c else PMF.pure (PKE.encResult none)
noncomputable def answers (P : ZpParams) (f : CT P → Word → PMF Word) :
    {m : ℕ} → (Fin m → Option (CT P)) → (Fin m → Word) → PMF (List Word)
  | 0,_,_ => PMF.pure []
  | m+1,t,c => (one P f (t 0) (c 0)).bind fun a => (answers P f (fun i => t i.succ) (fun i => c i.succ)).map (a::·)
noncomputable def evaluate (P : ZpParams) {m : ℕ} (ct : Fin m → Option (CT P))
    (f : CT P → Word → PMF Word) (r : (Fin m → Word) × ROM.State) :=
  (answers P f ct r.1).map fun out => (out,r.2)
theorem execution (P : ZpParams) (h : ROM.Params) (u : Schnorr.Stmt P) (f : CT P → Word → PMF Word) :
    ∀ {m : ℕ} (x : Fin m → Word) (s : ROM.State),
    let ct := fun i => parse P (x i)
    FSMixedDecrypt.run P h u f (List.ofFn x) s=
      (scan h (fun i => (ct i).map (point P ((Schnorr.rel P).encY u))) s).bind (evaluate P ct f)
  | 0,x,s => by simp [List.ofFn_zero,FSMixedDecrypt.run,scan,evaluate,answers]
  | m+1,x,s => by
    intro ct
    let tail := fun i : Fin m => parse P (x i.succ)
    let next := fun s' => scan h (fun i => (tail i).map (point P ((Schnorr.rel P).encY u))) s'
    have ih := execution P h u f (fun i : Fin m => x i.succ)
    rw [List.ofFn_succ,FSMixedDecrypt.run]
    cases eq : parse P (x 0) with
    | none =>
      simp only [eq,ct,Option.map_none,scan,PMF.bind_map,Function.comp_def,evaluate,answers,one,PMF.pure_bind,Fin.cons_succ,Fin.cons_zero]
      rw [ih,PMF.map_bind]
      apply congrArg (PMF.bind _);funext r
      simp [evaluate,PMF.map_comp,Function.comp_def]
    | some a =>
      simp only [eq,ct,Option.map_some,scan,PMF.bind_bind,PMF.bind_map,Function.comp_def,evaluate,answers,Fin.cons_succ,Fin.cons_zero,one]
      apply congrArg (PMF.bind _);funext r
      by_cases ok : checks P ((Schnorr.rel P).encY a.v) a.t r.1 a.z=true
      · simp only [ok,ite_true,PMF.map_bind,PMF.map_comp,Function.comp_def,ih]
        rw [PMF.bind_comm (f a r.1)]
        apply congrArg (PMF.bind _);funext w
        apply congrArg (PMF.bind _);funext v
        simp [evaluate,PMF.map_comp,Function.comp_def]
      · simp only [ok,ite_false,PMF.pure_bind,ih,PMF.map_bind]
        apply congrArg (PMF.bind _);funext v
        simp [evaluate,PMF.map_comp,Function.comp_def]

theorem congr_answers (P : ZpParams) (f g : CT P → Word → PMF Word) : ∀ {m : ℕ}
    (ct : Fin m → Option (CT P)) (c : Fin m → Word)
    (agree : ∀ i t,ct i=some t → checks P ((Schnorr.rel P).encY t.v) t.t (c i) t.z=true → f t (c i)=g t (c i)),
    answers P f ct c=answers P g ct c
  | 0,_,_,_ => rfl
  | m+1,ct,c,agree => by
    have head : one P f (ct 0) (c 0)=one P g (ct 0) (c 0) := by
      cases e : ct 0 with
      | none => rfl
      | some t =>
        by_cases ok : checks P ((Schnorr.rel P).encY t.v) t.t (c 0) t.z
        · simp [one,ok,agree 0 t e ok]
        · simp [one,ok]
    rw [answers,answers,head,congr_answers P f g (fun i => ct i.succ) (fun i => c i.succ) (fun i => agree i.succ)]
end Foundations.FSBatchTraceExecution
