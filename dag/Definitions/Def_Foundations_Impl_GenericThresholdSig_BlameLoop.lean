import Definitions.Def_Foundations_Impl_GenericThresholdSig_BlameTape

/-! # Ordered verification of a threshold signature's shares and collection of blame -/
namespace Foundations.GenericThresholdSig.BlameTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP MerkleBounds

def concatP (B : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 0
  | n+1 => rdN 1 0 39 (B+1) ⨾ mvL 41 1 B ⨾ concatP B n

theorem concat_shape (B n : ℕ) : (concatP B n).LoopFree ∧ (concatP B n).CoinFree := by
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih => exact ⟨⟨lf_rdN ..,lf_mvL ..,ih.1⟩,
      SchnorrM.SchnorrImpl.cf_seq (cf_rdN ..) (SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..) ih.2)⟩

theorem concat_count (B n : ℕ) : pcount (concatP B n) ≤ n*(12*(B+1))+1 := by
  induction n with
  | zero => simp [concatP,Prog.nop,pcount]
  | succ n ih =>
    simp only [concatP,pcount,pcount_rdN,pcount_mvL]
    rw [Nat.succ_mul n]
    omega

theorem concat_run (B : ℕ) (ws : List Word) (s : Store 42) (h0 : s 0 = encodeTuple ws)
    (h1 : s 1 = []) (h39 : s 39 = []) (hw : ∀ w ∈ ws, w.length ≤ B) :
    run (concatP B ws.length) s 41 = s 41 ++ ws.flatten := by
  induction ws generalizing s with
  | nil => simp [concatP,run_nop]
  | cons w ws ih =>
    have h := hw w (by simp)
    rw [List.length_cons,concatP,run_seq,run_rdN (by decide) (by decide) (by decide) w (encodeTuple ws) _ s
      (by simpa [encodeTuple_cons] using h0) h39 (by omega),run_seq,run_mvL (by decide)]
    rw [ih _ (by simp) (by simp [h1,List.drop_eq_nil_iff.mpr h]) (by simp [h39]) (fun z hz => hw z (by simp [hz]))]
    simp [h1,List.take_of_length_le h,List.append_assoc]

noncomputable def concatM (B n : ℕ) := boundedM (concatP B n) (n*(2*B+1))

theorem concatM_run (B : ℕ) (ws : List Word) (hw : ∀ w ∈ ws, w.length ≤ B) :
    (concatM B ws.length).run (encodeTuple ws) = PMF.pure ws.flatten := by
  have h := PackTape.tuple_len id ws B hw
  simp only [List.map_id_fun,id_eq,List.map_id] at h
  rw [concatM,run_boundedM _ (concat_shape ..).1 (concat_shape ..).2,List.take_of_length_le (by omega)]
  rw [concat_run _ _ _ (by simp [inputStore]) (by simp [inputStore]) (by simp [inputStore]) hw]
  simp [inputStore]

noncomputable def machine (S : Impl Signature.sig) (L t : ℕ) :=
  MapTape.applyAll (checkM S L) (concatM L t) L t

def tag (i : ℕ) := MultiTapeTM.frame (unary i)
noncomputable def jobs (b : Signature.Params) (n : ℕ) (pk m : Word) (pairs : List (ℕ × Word)) :=
  pairs.map (fun jw => job b (Threshold.share n pk jw.1) m jw.2 (tag jw.1))

open Classical in
theorem machine_run (b : Signature.Params) (S : Impl Signature.sig) (n : ℕ) (pk m : Word)
    (pairs : List (ℕ × Word)) (L : ℕ) (hl : (encodeTuple (jobs b n pk m pairs)).length ≤ L) :
    (machine S L pairs.length).run (encodeTuple (jobs b n pk m pairs)) =
      PMF.pure (encodeTuple (((pairs.filter (fun jw => ¬ok b S (Threshold.share n pk jw.1) m jw.2)).map
        (fun jw => unary jw.1)))) := by
  let failTag := fun (jw : ℕ × Word) => if ok b S (Threshold.share n pk jw.1) m jw.2 then [] else tag jw.1
  let js := jobs b n pk m pairs
  have hlen (w : Word) (hw : w ∈ js) : w.length ≤ L := by
    change (encodeTuple js).length ≤ L at hl
    rw [GGM.length_encodeTuple'] at hl
    have h := List.le_sum_of_mem (List.mem_map_of_mem (f:=fun z : Word => 2*z.length+1) hw)
    exact (by omega : w.length ≤ 2*w.length+1) |>.trans (h.trans hl)
  have hl' : js.length = pairs.length := by simp [js,jobs]
  have hdist : js.map (checkM S L).run = (pairs.map failTag).map PMF.pure := by
    simp only [js,jobs,List.map_map]
    apply List.map_congr_left
    intro a ha
    exact check_run _ _ _ _ _ _ _ (hlen _ (List.mem_map_of_mem (f:=fun jw : ℕ × Word => job b (Threshold.share n pk jw.1) m jw.2 (tag jw.1)) ha))
  have ht (w : Word) (hw : w ∈ pairs.map failTag) : w.length ≤ L := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    have h := hlen _ (List.mem_map_of_mem (f:=fun jw : ℕ × Word => job b (Threshold.share n pk jw.1) m jw.2 (tag jw.1)) ha)
    change (job b (Threshold.share n pk a.1) m a.2 (tag a.1)).length ≤ L at h
    simp only [job,List.length_append] at h
    simp only [failTag]; split <;> simp_all <;> omega
  have eq : (pairs.map failTag).flatten =
      encodeTuple ((pairs.filter (fun jw => ¬ok b S (Threshold.share n pk jw.1) m jw.2)).map (fun jw => unary jw.1)) := by
    clear ht hdist hl' hlen hl js
    induction pairs with
    | nil => simp [encodeTuple_nil]
    | cons a as ih =>
      by_cases h : ok b S (Threshold.share n pk a.1) m a.2 <;>
        simp [failTag,h,tag,encodeTuple_cons] at * <;> exact ih
  change (MapTape.applyAll _ _ L pairs.length).run (encodeTuple js) = _
  rw [← hl',MapTape.applyAll_run _ _ js L hl,hdist,GenericThresholdDec.seq_pure,PMF.pure_bind]
  simpa [hl',eq] using concatM_run L (pairs.map failTag) ht

end Foundations.GenericThresholdSig.BlameTape
