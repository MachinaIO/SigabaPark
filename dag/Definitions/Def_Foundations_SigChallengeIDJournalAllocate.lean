import Definitions.Def_Foundations_SigChallengeIDJournalFrame

/-! # Verifier challenge sampling inside the shared tape packet
The verifier journal uses six registers inside a twelve-tape forwarding
routine. The other registers retain the verification key, saved candidate,
prover occupancy, attempt flag and phase across the random computation.
-/
namespace Foundations.SigChallengeIDJournalAllocate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP
open SigChallengeIDControlPorts (W)
open SigChallengeIDSlotOpening (bank)
open SigChallengeIDVerifierJournal (Row journal prefixP saveP)
open SigChallengeIDJournalFrame (staged)
open MultiTapeTM (frame)

def emb (i : Fin 6) : Fin 12 := ⟨i.val,by omega⟩
theorem inject : Function.Injective emb := fun _ _ h => Fin.ext (congrArg (fun x : Fin 12 => x.val) h)
def work (q a j c : W) (p t : Bool) (v s l : W) := Function.update (staged q a p t v s j l) 4 c

theorem restricted (q a j c : W) (p t : Bool) (v s l : W) :
    work q a j c p t v s l ∘ emb = Function.update (bank q a j) 4 c := by
  funext i;fin_cases i <;> rfl

theorem local_run (P : Prog 6) (q a j c a' j' : W) (p t : Bool) (v s l : W)
    (h : P.run (Function.update (bank q a j) 4 c)=bank q a' j') :
    (P.map emb).run (work q a j c p t v s l)=staged q a' p t v s j' l := by
  rw [run_map inject,restricted,h]
  funext i
  by_cases hi : i.val<6
  · let k : Fin 6 := ⟨i.val,hi⟩
    have he : i=emb k := rfl
    rw [he,inject.extend_apply]
    exact (show ∀ j : Fin 6,bank q a' j' j=staged q a' p t v s j' l (emb j) by intro j;fin_cases j <;> rfl) k
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨k,rfl⟩;exact hi k.isLt)]
    fin_cases i <;> first | rfl | exact False.elim (hi (by decide))

theorem blank (q a j : W) (p t : Bool) (v s l : W) :
    work q a j [] p t v s l=staged q a p t v s j l := by
  funext i;fin_cases i <;> rfl

theorem cf_map (P : Prog 6) : (P.map emb).coinFreeB=P.coinFreeB := by
  induction P <;> simp_all [Prog.map,coinFreeB]
theorem lf_map (P : Prog 6) : (P.map emb).LoopFree ↔ P.LoopFree := by
  induction P <;> simp_all [Prog.map,LoopFree]
theorem size_map (P : Prog 6) : (P.map emb).pcount=P.pcount := by
  induction P <;> simp_all [Prog.map,pcount]

def program (p : Bool) (n B : ℕ) : Prog 12 :=
  (prefixP B).map emb ⨾ coinsL 4 5 n ⨾ (saveP p n).map emb

theorem law (p t : Bool) (n B : ℕ) (q v s l : W) (xs : List Row) (hs : xs.length≤B) :
    (program p n B).law (staged q [] p t v s (journal xs) l)=(uniformWord n).map (fun c =>
      staged q (encodeTuple [unary xs.length,c]) p t v s (journal (xs++[some (c,p)])) l) := by
  have pre := local_run (prefixP B) q [] (journal xs) [] (frame (unary xs.length)) (journal xs) p t v s l
    (by have eq : Function.update (bank q [] (journal xs)) 4 []=bank q [] (journal xs) := by
          funext i;fin_cases i <;> rfl
        rw [eq]; exact SigChallengeIDVerifierJournal.prefix_run B q xs hs)
  rw [blank] at pre
  have cf : ((prefixP B).map emb).CoinFree := (cf_map _).trans (SigChallengeIDVerifierJournal.prefix_shape B).2
  rw [program,law_seq,law_eq_run_of_coinFree _ cf,pre,PMF.pure_bind,
    law_seq,law_coinsL (by decide) _ _ (by rfl),PMF.bind_map]
  change (uniformWord n).bind _ = (uniformWord n).bind _
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  have cf' : ((saveP p n).map emb).CoinFree := (cf_map _).trans (SigChallengeIDVerifierJournal.save_shape p n).2
  rw [Function.comp_apply,law_eq_run_of_coinFree _ cf']
  exact congrArg PMF.pure (local_run _ _ _ _ _ _ _ _ _ _ _ _
    (SigChallengeIDVerifierJournal.save_run p n q c xs (BitString.length_of_mem_support_uniformList hc).le))

theorem shape (p : Bool) (n B : ℕ) : (program p n B).LoopFree :=
  ⟨(lf_map _).2 (SigChallengeIDVerifierJournal.prefix_shape B).1,lf_coinsL ..,
    (lf_map _).2 (SigChallengeIDVerifierJournal.save_shape p n).1⟩

theorem size (p : Bool) (n B : ℕ) : (program p n B).pcount≤32*(B+n+2) := by
  simpa [program,SigChallengeIDVerifierJournal.program,pcount,size_map,pcount_coinsL] using
    SigChallengeIDVerifierJournal.size p n B

end Foundations.SigChallengeIDJournalAllocate
