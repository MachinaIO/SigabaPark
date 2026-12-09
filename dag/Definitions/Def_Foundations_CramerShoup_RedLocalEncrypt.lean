import Definitions.Def_Foundations_CramerShoup_RedReturnEnc

/-! # The complete local encryption channel on either packed state -/
namespace Foundations.CSM.LocalEncrypt
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode QueryState
variable (C : CramerShoup.Comp)

noncomputable def body (nested b : Bool) :=
  (SelectCall.choose C b).andThenLin ((machine C (EncArgs.code C nested)).andThenLin
    ((normCall C (C.e.machine AE.Alg.enc)).andThenLin (machine C ReturnEnc.code)))

theorem bounded (nested b : Bool) : Bounded (fun C _ => body C nested b) :=
  Bounded.seq (SelectCall.bounded_choose b) (Bounded.seq (EncArgs.bounded nested)
    (Bounded.seq (bounded_normCall _ (fun C t => (component_costs C t).2.2.1)) ReturnEnc.bounded))

theorem selection (h : C.pC.msgLens = C.p.msgLens) (b : Bool) (q : Word) :
    SelectCall.selected C b q = EncArgs.encoded (CPACipher.lorPair C.pC b q) := by
  simpa only [SelectCall.selected,EncArgs.encoded,h] using MessageSelect.chosen_law C.pC b q

theorem message_len (h : C.pC.msgLens = C.p.msgLens) (b : Bool) (q : Word) :
    ((CPACipher.lorPair C.pC b q).getD []).length ≤ Sz C := by
  unfold CPACipher.lorPair
  split
  next l r _ =>
    split
    next hh =>
      obtain ⟨hl,hr,_⟩ := hh
      have hm (z : Word) (hz : Cipher.IsMsg C.pC z) : z.length ≤ Sz C := by
        have hp : z.length ∈ C.p.msgLens := h ▸ hz
        have := ElGamalM.le_length_encFinset hp
        unfold Sz; omega
      cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Option.getD_some] <;> apply hm <;> assumption
    next => simp
  next => simp

theorem mark_bound (s : Data) (m : Option Word) (hs : QueryState.Fits C s) :
    (EncArgs.mark s m).length ≤ 300*Sz C := by
  have hp : 1 ≤ Sz C := by unfold Sz; omega
  unfold QueryState.Fits mass at hs
  unfold EncArgs.mark; split <;> simp [QueryState.pre,encodeTuple_cons,encodeTuple_nil] <;> omega

theorem call_bound (nested : Bool) (s : Data) (m : Option Word)
    (hs : QueryState.Fits C s) (hm : (m.getD []).length ≤ Sz C) :
    (EncArgs.output C nested s m).length ≤ nn C := by
  have hp := mark_bound C s m hs
  have hst := QueryState.size C nested s hs
  have hpw : (pwC C).length + 1 ≤ Sz C := by unfold Sz; omega
  unfold QueryState.Fits mass at hs
  simp [EncArgs.output,EncArgs.arg,encodeTuple_cons,encodeTuple_nil,nn,Nb]; omega

noncomputable def law (s : Data) (b : Bool) (q : Word) : PMF (Word × Data) :=
  let m := CPACipher.lorPair C.pC b q
  (AE.enc C.pC C.e s.key (m.getD [])).map (ReturnEnc.update s (EncArgs.mark s m))

private theorem finish (M R : Machine) (x : Word) (μ : PMF Word) (f g : Word → Word)
    (hM : M.run x = μ.map f) (hr : ∀ c ∈ μ.support, R.run (f c) = PMF.pure (g c)) :
    (M.andThenLin R).run x = μ.map g := by
  rw [Machine.run_andThenLin,hM,PMF.bind_map,← PMF.bind_pure_comp]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ hr

theorem run (nested b : Bool) (s : Data) (q : Word) (hs : QueryState.Fits C s) (hq : q.length < Nb C)
    (hdom : C.pC.msgLens = C.p.msgLens) :
    (body C nested b).run (encodeTuple [packet nested s,q]) =
      (law C s b q).map fun r => encodeTuple [r.1,packet nested r.2] := by
  let m := CPACipher.lorPair C.pC b q
  let st := packet nested s
  have hst := QueryState.size C nested s hs
  have hp : 1 ≤ Sz C := by unfold Sz; omega
  have hsn : st.length < nn C := by unfold st nn Nb; omega
  have hsI : (encodeTuple [MultiTapeTM.frame q,st]).length ≤ nn C := by
    unfold st; simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have hm := message_len C hdom b q
  rw [body,Machine.run_andThenLin,SelectCall.run_choose C b st q hsn hq hsI,selection C hdom,PMF.pure_bind,
    Machine.run_andThenLin,EncArgs.run C nested s m hs hm,PMF.pure_bind]
  simp only [law,PMF.map_comp]
  apply finish _ _ _ (AE.enc C.pC C.e s.key (m.getD [])) (fun c => encodeTuple [c,EncArgs.mark s m,st]) _
  · unfold EncArgs.output
    rw [run_normCall C (C.e.machine AE.Alg.enc) _ _ (call_bound C nested s m hs hm) (by change Te C ≤ Nb C; unfold Nb Sz; omega)]
    rw [EncArgs.arg,cipher_raw]
  · intro c hc
    have h := hc
    rw [← cipher_raw] at h
    have bound := decoded_length _ _ _ h
    change c.length ≤ Te C at bound
    exact ReturnEnc.run C nested s _ c hs (mark_bound C s m hs) (by unfold Sz; omega)

end Foundations.CSM.LocalEncrypt
