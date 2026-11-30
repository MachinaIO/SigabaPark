import Definitions.Def_Foundations_PKEHeaderForwardCore

/-! Encryption channel of the uniform header reduction, including malformed
requests, the single-challenge rule, and recording empty host ciphertexts. -/
namespace Foundations.PKE.HeaderEncCall
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib ElGamalM EtMR
open HeaderDriver HeaderGate
open AuthenticatedHeader (Log)

def capacity (N Q D C : ℕ) := N+20*Q+3*D+2*C+20

def prep (p : Params) (D T C Q : ℕ) (single : Bool) : Prog 42 :=
  guardP p D Q (storeCap D T C Q) T C true single ⨾ .ifBit 29 (pre Q C) (keepP [2])

noncomputable def machine (M : Machine) (p : Params) (D T C Q : ℕ) (single : Bool) :=
  let N := storeCap D T C Q
  HeaderForwardCore.routine M encOp (prep p D T C Q single) (save N C D) Q (capacity N Q D C) C

theorem guard_clean (w st : Word) : (keepP [2]).run (HeaderGate.guarded w st false)=lv [] st := by
  funext i
  rw [run_keepP]
  by_cases h : i=2 <;> simp [h,HeaderGate.guarded,input,lv]

theorem gate_after (P : Prog 42) (w st : Word) (b : Bool) :
    (.ifBit 29 P (keepP [2]) : Prog 42).run (HeaderGate.guarded w st b) =
    if b then P.run (HeaderGate.guarded w st true) else lv [] st := by
  cases b
  · rw [run_ifBit,if_neg (by simp [HeaderGate.guarded,Tape.hd])]
    exact guard_clean w st
  · rw [run_ifBit,if_pos (by simp [HeaderGate.guarded,Tape.hd])]
    rfl

theorem prep_flags (p : Params) (D T C Q : ℕ) (single : Bool) :
    (prep p D T C Q single).LoopFree ∧ (prep p D T C Q single).CoinFree :=
  ⟨⟨(guard_flags ..).1,(pre_flags ..).1,lf_keepP _⟩,
   cf_seq2 (guard_flags ..).2 (cf_ifBit' (pre_flags ..).2 (cf_keepP _))⟩

theorem staged_fits (st d r : Word) (C B : ℕ) (hs : st.length≤B) (hd : d.length≤B)
    (hr : 2*r.length+1+C≤B) : Fits (staged st d r C) (fun _ => B) := by
  apply fits_upd (fits_upd (fits_lv (by simp) hs) _ hd)
  simp [length_frame];omega

theorem enc_canonical (p : Params) (D : ℕ) (w m v d : Word) (ha : HeaderRelay.admit p D w=some (m,v,d)) :
    w=encodeTuple [m,v,d] := by
  unfold HeaderRelay.admit at ha
  cases h : decodeArgs 3 w with
  | none => simp [h] at ha
  | some ws =>
    obtain _|⟨a,_|⟨b,_|⟨z,_|⟨_,_⟩⟩⟩⟩ := ws <;> simp [h] at ha
    obtain ⟨_,rfl,rfl,rfl⟩ := ha
    exact (EtM.decodeArgs_some h).2.symm

theorem joint_runs {S : Type} (M : Machine) (p : Params) (D T C Q : ℕ) (single : Bool)
    (O : Fin 2 × Word → StateT S PMF Word) (hO : ∀ q t,∀ a∈(O q t).support,a.1.length≤C)
    (w : Word) (s : Word × Log) (hw : w.length≤Q) (hs : invariant D T C Q s) :
    Relay.FwdRuns O (machine M p D T C Q single) (Inline.layout w [] (stateWord s))
    (fun t => (joint p D T single O (encOp.castSucc.castSucc,w) (s,t)).map fun r =>
      (Inline.layout w r.1 (stateWord r.2.1),r.2.2)) := by
  obtain ⟨pk,L⟩ := s
  let st := stateWord (pk,L)
  let N := storeCap D T C Q
  let B := capacity N Q D C
  let U := prep p D T C Q single
  let V := save N C D
  let ok := decide (L.length<limit true single T) && queryOK p D true w
  have hsN := fit_store D T C Q _ hs
  have hB : N≤B := by unfold B capacity;omega
  have hQ : Q≤B := by unfold B capacity;omega
  have hC : C≤B := by unfold B capacity;omega
  have guard := guard_law p D Q N T C true single w pk L hsN hw (fun z hz => (hs.2.2 z hz).1)
  have aux : U.run (input w st) =
      if ok then (pre Q C).run (HeaderGate.guarded w st true) else lv [] st := by
    rw [show U=guardP p D Q N T C true single ⨾ .ifBit 29 (pre Q C) (keepP [2]) from rfl,
      run_seq,guard,gate_after]
  change Relay.FwdRuns O (HeaderForwardCore.routine M encOp U V Q B C) _ _
  by_cases yes : ok=true
  · obtain ⟨hroom,ha⟩ := Bool.and_eq_true_iff.mp yes
    have lt := of_decide_eq_true hroom
    obtain ⟨hn,honce⟩ := (limit_law true single T L).mp lt
    have hh : ¬(single ∧ L≠[]) := by simpa using honce
    obtain ⟨⟨m,v,d⟩,had⟩ := Option.isSome_iff_exists.mp (show (HeaderRelay.admit p D w).isSome from ha)
    have can := enc_canonical p D w m v d had
    have hlen := can ▸ hw
    simp [ElGamalR.length_encodeTuple] at hlen
    have hd := (HeaderRelay.admissible p D had).2.2.2
    have prep' : U.run (input w st)=staged st d (request m v d) C := by
      rw [aux,if_pos yes,can,pre_law _ _ _ _ _ _ (by omega) (by omega) (by omega)]
    have hc' : (request m v d).length≤8*Q+2 := by
      simp [request,AuthenticatedHeader.pack,ElGamalR.length_encodeTuple];omega
    have hf := HeaderForwardCore.forward_runs M encOp U V Q B C O w st d (request m v d) id
      (fun c => stateWord (pk,L++[(c,d)])) (prep_flags ..) (save_flags ..) hw hQ (hsN.trans hB) hC
      (by unfold B capacity;omega) prep' (staged_fits _ _ _ _ _ (hsN.trans hB) (by omega)
        (by unfold B capacity;omega)) (by
        intro c hc
        apply save_law N C D pk c d _ L hc hd.le hsN
        apply fit_store
        refine ⟨hs.1,by simp;omega,?_⟩
        intro z hz
        rcases List.mem_append.mp hz with hz|hz
        · exact hs.2.2 z hz
        · obtain rfl := List.mem_singleton.mp hz;exact ⟨hc,hd⟩)
      (hO (encOp,request m v d))
    simpa only [joint,dispatch,Fin.lastCases_castSucc,capped,hn,ite_true,HeaderRelay.handler,
      hh,ite_false,had,PMF.map_comp,Function.comp_def,attach,request,id_eq] using hf
  · have hp : U.run (input w st)=lv [] st := by rw [aux,if_neg yes]
    have hh := HeaderForwardCore.local_runs M encOp U V Q B C O w st [] st (prep_flags ..) hw hQ (hsN.trans hB) hp
    simp only [joint,dispatch,Fin.lastCases_castSucc,capped]
    by_cases hn : L.length<T
    · by_cases honce : single ∧ L≠[]
      · simpa [hn,HeaderRelay.handler,honce,attach,st] using hh
      · have hl := (limit_law true single T L).mpr ⟨hn,by simpa using honce⟩
        have ha : HeaderRelay.admit p D w=none := by
          cases h : HeaderRelay.admit p D w with
          | none => rfl
          | some a => simp [ok,queryOK,hl,h] at yes
        simpa [hn,HeaderRelay.handler,honce,ha,attach,st] using hh
    · simpa [hn,attach,st] using hh

end Foundations.PKE.HeaderEncCall
