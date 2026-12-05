import Definitions.Def_Foundations_ConversationBatch

/-! # Preparing the hybrid test from a key and one supplied conversation -/
namespace Foundations.ConversationQueue
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM ElGamalM GlueP
open ConversationBatch (W)

def queue (B : ℕ) : ℕ → Prog 42
  | 0 => frmL 41 B [1,2]
  | n+1 => .prim (.copy 3 1) ⨾ frmN 41 3 B ⨾ queue B n

theorem flags (B n : ℕ) : (queue B n).LoopFree ∧ (queue B n).CoinFree := by
  induction n with
  | zero => exact ⟨lf_frmL ..,cf_frmL ..⟩
  | succ n ih => exact ⟨⟨trivial,lf_frmN ..,ih.1⟩,
      SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq (cf_frmN ..) ih.2)⟩

theorem count (B n : ℕ) : pcount (queue B n) = n*(5*B+3)+2*(5*B+2)+1 := by
  induction n with
  | zero => simp [queue,pcount_frmL]
  | succ n ih => simp [queue,pcount,pcount_frmN,ih];ring

theorem emit (B n : ℕ) (s : Store 42) (h₁ : (s 1).length ≤ B) (h₂ : (s 2).length ≤ B) :
    run (queue B n) s 41 = s 41 ++ encodeTuple (List.replicate n (s 1) ++ [s 1,s 2]) := by
  induction n generalizing s with
  | zero =>
    rw [queue,run_frmL 41 B [1,2] s (by decide) (by decide) (by simpa using And.intro h₁ h₂)]
    simp
  | succ n ih =>
    rw [queue,run_seq,run_seq,run_prim,run_frmN (by decide) _ _ (by simpa [Prim.apply] using h₁),ih]
    all_goals simp [Prim.apply,List.replicate_succ,encodeTuple_cons,List.append_assoc,h₁,h₂]

noncomputable def prepare (B n : ℕ) := parseM [1,2] (queue B n) (B+1) (4*B+2)

theorem prepare_run (B n : ℕ) (k v : W) (hk : k.length ≤ B) (hv : v.length ≤ B) :
    (prepare B n).run (encodeTuple [k,v]) = PMF.pure (encodeTuple (List.replicate n k++[k,v])) := by
  rw [prepare,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by intro w hw; simp at hw; rcases hw with rfl|rfl <;> omega)
    (by simp [encodeTuple_cons,encodeTuple_nil];omega),emit]
  all_goals simp [ld,updApp,hk,hv]

theorem prepare_cost (B n : ℕ) : (prepare B n).cost ≤
    KM * (4*B+2+2*(8*(B+1)+2)+(n*(5*B+3)+2*(5*B+2)+1)+2)^2 := by
  simpa only [prepare,count,List.length_cons,List.length_nil] using
    cost_parseM_le [1,2] (flags B n).1 (B+1) (4*B+2)

noncomputable def machine (R S D : Machine) (F i j : ℕ) :=
  (prepare F (i+j)).andThenLin (ConversationBatch.machine R S D F i j 2)

theorem law (R S D : Machine) (F i j : ℕ) (key v : W)
    (hr : R.time ≤ F) (hs : S.time ≤ F) (hk : key.length ≤ F) (hv : v.length ≤ F) :
    (machine R S D F i j).run (encodeTuple [key,v]) =
    TranscriptHybrid.draws (R.run key) i (fun a => TranscriptHybrid.draws (S.run key) j
      (fun b => D.run (encodeTuple ([key,v]++a++b)))) := by
  rw [machine,Machine.run_andThenLin,prepare_run _ _ _ _ hk hv,PMF.pure_bind,List.replicate_add]
  exact ConversationBatch.hybrid_run R S D F i j key v hr hs hk hv

end Foundations.ConversationQueue
