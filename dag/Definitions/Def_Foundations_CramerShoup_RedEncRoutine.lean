import Definitions.Def_Foundations_CramerShoup_RedEncHistory
import Definitions.Def_Foundations_CramerShoup_RedJointCost

/-! # Local encryption as a forwarding routine on the shared tape layout -/
namespace Foundations.CSM.EncRoutine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode QueryState
variable (C : CramerShoup.Comp)

theorem fits_output (nested : Bool) (s : Data) (p c : Word) (hs : QueryState.Fits C s)
    (hp : p.length ≤ 300*Sz C) (hc : c.length ≤ Sz C) :
    (ReturnEnc.update s p c).1.length < nn C ∧ (packet nested (ReturnEnc.update s p c).2).length < nn C := by
  have hs0 := QueryState.size C nested s hs
  have hseed := (Access.seed_size C nested s hs).1
  have hpos : 1 ≤ Sz C := by unfold Sz; omega
  unfold QueryState.Fits mass at hs
  by_cases h : p = []
  · simp [ReturnEnc.update,h]; unfold nn Nb; omega
  · simp only [ReturnEnc.update,h,ite_false,List.length_append,length_frame]
    change _ ∧ (encodeTuple [s.witness,s.view,p ++ MultiTapeTM.frame c] ++ seed nested s).length < nn C
    simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; omega

theorem support (nested b : Bool) (s : Data) (q : Word) (hs : QueryState.Fits C s)
    (r : Word × Data) (hr : r ∈ (LocalEncrypt.law C s b q).support) :
    r.1.length < nn C ∧ (packet nested r.2).length < nn C := by
  unfold LocalEncrypt.law at hr
  rw [PMF.support_map,Set.mem_image] at hr
  obtain ⟨c,hc,rfl⟩ := hr
  rw [← cipher_raw] at hc
  have h := decoded_length _ _ _ hc
  change c.length ≤ Te C at h
  exact fits_output C nested s _ c hs (LocalEncrypt.mark_bound C s _ hs) (by unfold Sz; omega)

noncomputable def routine (ops : ℕ) (nested b : Bool) (Mc : Machine)
    (ht : (LocalEncrypt.body C nested b).tapes ≤ Mc.tapes) (L B : ℕ) :=
  LocalRoutine.routine C ops Mc (LocalEncrypt.body C nested b) ht L B false

theorem runs {ops : ℕ} {T : Type} (O : Fin ops × Word → StateT T PMF Word)
    (nested b : Bool) (Mc : Machine) (ht : (LocalEncrypt.body C nested b).tapes ≤ Mc.tapes)
    (L B : ℕ) (s : Data) (q : Word) (hs : QueryState.Fits C s) (hL : L+1 < Nb C)
    (hB : 4*nn C+4 ≤ B) (htime : (LocalEncrypt.body C nested b).time ≤ B)
    (hdom : C.pC.msgLens = C.p.msgLens) :
    Relay.FwdRuns O (routine C ops nested b Mc ht L B) (Inline.layout q [] (packet nested s))
      (fun u => (LocalEncrypt.law C s b (q.take (L+1))).map fun r =>
        (Inline.layout q r.1 (packet nested r.2),u)) := by
  let x := q.take (L+1)
  have hx : x.length < Nb C := (List.length_take_le ..).trans_lt hL
  have hl := QueryState.size C nested s hs
  have hn : (packet nested s).length ≤ nn C := by unfold nn Nb; omega
  let f := fun r : Word × Data => (r.1,packet nested r.2)
  have h := LocalRoutine.runs_step C O Mc (LocalEncrypt.body C nested b) ht L B q (packet nested s)
    (by unfold nn; omega) hn (by omega) htime (by
      simp [LocalRoutine.input,encodeTuple_cons,encodeTuple_nil]; have := List.length_take_le (L+1) q
      unfold nn at *; omega) ((LocalEncrypt.law C s b x).map f) (by
      simpa only [LocalRoutine.input,Bool.false_eq_true,ite_false,f,PMF.map_comp,Function.comp_def] using
        LocalEncrypt.run C nested b s x hs hx hdom) (by
      intro r hr; rw [PMF.support_map,Set.mem_image] at hr
      obtain ⟨v,hv,rfl⟩ := hr
      exact support C nested b s x hs v hv)
  simpa only [routine,PMF.map_comp,Function.comp_def,f,x] using h

theorem resources (ops : ℕ) (nested b : Bool) (Mc : Machine)
    (ht : (LocalEncrypt.body C nested b).tapes ≤ Mc.tapes) (L B Y : ℕ) (hY : 1 ≤ Y)
    (hn : nn C ≤ Y) (hl : L ≤ Y) (hB : B ≤ Y) (hm : (LocalEncrypt.body C nested b).cost ≤ Y) :
    let R := routine C ops nested b Mc ht L B
    R.time ≤ 1000000*Y^2 ∧ Fintype.card R.State ≤ 1000000*Y^2 :=
  RedJointCost.local_bound C ops Mc _ ht L B Y false hY hn hl hB hm

end Foundations.CSM.EncRoutine
