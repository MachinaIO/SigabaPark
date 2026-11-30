import Definitions.Def_Foundations_PKEHeaderDecCall

/-! The decryption channel implements the full authenticated-header replay policy. -/
namespace Foundations.PKE.HeaderDecCall
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib ElGamalM EtMR
open HeaderDriver HeaderGate HeaderReplay
open AuthenticatedHeader (Log)

theorem pre_flags (N Q C D T : ℕ) : (pre N Q C D T).LoopFree ∧ (pre N Q C D T).CoinFree := by
  have a : (start N Q).LoopFree ∧ (start N Q).CoinFree :=
    ⟨⟨(read_flags _).1,trivial,trivial,lf_rdN ..,lf_rdN ..,trivial,trivial,trivial,trivial⟩,
    cf_seq2 (read_flags _).2 (cf_seq2 rfl (cf_seq2 rfl (cf_seq2 (cf_rdN ..) (cf_seq2 (cf_rdN ..) rfl))))⟩
  have l (b : Bool) : (localP b).LoopFree ∧ (localP b).CoinFree := by
    cases b <;> exact ⟨⟨trivial,trivial,trivial,lf_keepP _⟩,cf_seq2 rfl (cf_seq2 rfl (cf_seq2 rfl (cf_keepP _)))⟩
  have f : (freshP Q C).LoopFree ∧ (freshP Q C).CoinFree :=
    ⟨⟨lf_frmN ..,DHM.lf_emitW ..,trivial,lf_keepP _⟩,cf_seq2 (cf_frmN ..) (cf_seq2 (NumberKit.coinFree_emitW ..) (cf_seq2 rfl (cf_keepP _)))⟩
  exact ⟨⟨a.1,(HeaderReplay.flags ..).1,(l false).1,f.1,(l true).1⟩,
    cf_seq2 a.2 (cf_seq2 (HeaderReplay.flags ..).2 (cf_ifBlank' (l false).2 (cf_ifBit' f.2 (l true).2)))⟩

def prep (p : Params) (D T C Q : ℕ) (single : Bool) : Prog 42 :=
  let N := storeCap D T C Q
  guardP p D Q N T C false single ⨾ .ifBit 29 (pre N Q C D T) (keepP [2])

noncomputable def machine (M : Machine) (p : Params) (D T C Q : ℕ) (single : Bool) :=
  let N := storeCap D T C Q
  HeaderForwardCore.routine M decOp (prep p D T C Q single) (HeaderDecReturn.program p D C) Q
    (HeaderEncCall.capacity N Q D C) C

theorem prep_flags (p : Params) (D T C Q : ℕ) (single : Bool) :
    (prep p D T C Q single).LoopFree ∧ (prep p D T C Q single).CoinFree :=
  ⟨⟨(guard_flags ..).1,(pre_flags ..).1,lf_keepP _⟩,
   cf_seq2 (guard_flags ..).2 (cf_ifBit' (pre_flags ..).2 (cf_keepP _))⟩

theorem canonical (D : ℕ) (w c d : Word) (ha : HeaderRelay.decFields D w=some (c,d)) :
    w=entry (c,d) := by
  unfold HeaderRelay.decFields at ha
  cases h : decodeArgs 2 w with
  | none => simp [h] at ha
  | some ws =>
    obtain _|⟨a,_|⟨b,_|⟨_,_⟩⟩⟩ := ws <;> simp [h] at ha
    obtain ⟨_,rfl,rfl⟩ := ha
    exact (EtM.decodeArgs_some h).2.symm

theorem joint_runs {S : Type} (M : Machine) (p : Params) (D T C Q : ℕ) (single : Bool)
    (O : Fin 2 × Word → StateT S PMF Word) (hO : ∀ q t,∀ a∈(O q t).support,a.1.length≤C)
    (w : Word) (s : Word × Log) (hw : w.length≤Q) (hs : invariant D T C Q s) :
    Relay.FwdRuns O (machine M p D T C Q single) (Inline.layout w [] (stateWord s))
    (fun t => (joint p D T single O (decOp.castSucc.castSucc,w) (s,t)).map fun r =>
      (Inline.layout w r.1 (stateWord r.2.1),r.2.2)) := by
  obtain ⟨pk,L⟩ := s
  let st := stateWord (pk,L)
  let N := storeCap D T C Q
  let B := HeaderEncCall.capacity N Q D C
  let U := prep p D T C Q single
  let V := HeaderDecReturn.program p D C
  let ok := decide (L.length<T) && queryOK p D false w
  have hsN := fit_store D T C Q _ hs
  have hB : N≤B := by unfold B HeaderEncCall.capacity;omega
  have hQ : Q≤B := by unfold B HeaderEncCall.capacity;omega
  have hC : C≤B := by unfold B HeaderEncCall.capacity;omega
  have aux : U.run (input w st) = if ok then (pre N Q C D T).run (HeaderGate.guarded w st true) else lv [] st := by
    rw [show U=guardP p D Q N T C false single ⨾ .ifBit 29 (pre N Q C D T) (keepP [2]) from rfl,
      run_seq,guard_law p D Q N T C false single w pk L hsN hw (fun z hz => (hs.2.2 z hz).1),HeaderEncCall.gate_after]
    rfl
  change Relay.FwdRuns O (HeaderForwardCore.routine M decOp U V Q B C) _ _
  have loc := HeaderForwardCore.local_runs M decOp U V Q B C O w st
  have ne : decOp≠encOp := by decide
  simp only [joint,dispatch,Fin.lastCases_castSucc,capped]
  by_cases hn : L.length<T
  · simp only [hn,ite_true,HeaderRelay.handler,ne,ite_false]
    cases ha : HeaderRelay.decFields D w with
    | none =>
      have h : ok=false := by simp [ok,queryOK,ha]
      simpa [st,attach] using loc [] st (prep_flags ..) hw hQ (hsN.trans hB) (by rw [aux,h];rfl)
    | some v =>
      obtain ⟨c,d⟩ := v
      have h : ok=true := by simp [ok,queryOK,ha,hn]
      have can := canonical D w c d ha
      have hl := can ▸ hw
      simp [entry,ElGamalR.length_encodeTuple] at hl
      have hd := HeaderRelay.dec_width D ha
      have law := pre_law N Q C D T pk c d L hsN (by omega) (by omega) hs.2
      rw [← can] at law
      by_cases exactHit : (c,d)∈L
      · simpa [st,attach,exactHit] using loc [] st (prep_flags ..) hw hQ (hsN.trans hB)
          (by rw [aux,h];simpa [exactHit] using law)
      · by_cases seen : c∈L.map Prod.fst
        · simpa [st,attach,exactHit,seen,encResult] using loc [false] st (prep_flags ..) hw hQ (hsN.trans hB)
            (by rw [aux,h];simpa [exactHit,seen] using law)
        · have hf := HeaderForwardCore.forward_runs M decOp U V Q B C O w st d c
            (AuthenticatedHeader.unpack p d) (fun _ => st) (prep_flags ..) (HeaderDecReturn.flags ..) hw hQ
            (hsN.trans hB) hC (by omega) (by rw [aux,h];simpa [exactHit,seen] using law)
            (HeaderEncCall.staged_fits _ _ _ _ _ (hsN.trans hB) (by omega) (by unfold B HeaderEncCall.capacity;omega))
            (fun z hz => HeaderDecReturn.law p D C st d c z hd hz) (hO (decOp,c))
          simpa [exactHit,seen,attach,st,PMF.map_comp,Function.comp_def] using hf
  · have h : ok=false := by simp [ok,hn]
    simpa [hn,attach,st] using loc [] st (prep_flags ..) hw hQ (hsN.trans hB) (by rw [aux,h];rfl)

end Foundations.PKE.HeaderDecCall
