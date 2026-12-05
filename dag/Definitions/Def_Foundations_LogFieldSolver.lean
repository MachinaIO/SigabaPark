import Definitions.Def_Foundations_LogFieldRoutes
import Definitions.Def_Foundations_RevocationTreeReceiver

/-! # Costed random self-reduction for finite-field discrete logarithms
Boneh–Shoup Theorem 10.2, pp. 411–412. The single machine accepts the
original encoded element as input. It randomizes, invokes the average-case
solver, validates its proposed scalar, and subtracts the saved shift. Every
response other than a canonical correct scalar is converted to failure.
-/
namespace Foundations.LogFieldSolver
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open LogFieldShift LogFieldCorrect LogFieldRoutes ShamirRoot SchnorrM.SchnorrImpl GlueP

noncomputable def box (L : ℕ) : Stage :=
  ⟨RevocationTree.Device.frameM L,RevocationTree.Device.frameCost L,RevocationTree.Device.frame_cost L⟩

noncomputable def clip (W : ℕ) : Stage := ⟨truncMP W,_,cost_truncMP W⟩
noncomputable def query (P : ZP) (T : ℕ) (A : Machine) : Stage :=
  first (room P T) (ShamirRoot.seq ⟨A,A.cost,le_rfl⟩ (clip (Sw P)))
noncomputable def postCheck (P : ZP) (h : P.Valid) (T : ℕ) :=
  ShamirRoot.seq (correctInput P T) (ShamirRoot.seq (first (room P T) (correct P h T)) (release P T))
noncomputable def test (P : ZP) (h : P.Valid) (T : ℕ) :=
  ShamirRoot.seq (checkInput P T) (ShamirRoot.seq (first (room P T) (verify P h)) (postCheck P h T))
noncomputable def solve (P : ZP) (h : P.Valid) (T : ℕ) (A : Machine) :=
  ShamirRoot.seq (box P.width) (ShamirRoot.seq (draw P T) (ShamirRoot.seq (copyInput P T)
    (ShamirRoot.seq (query P T A) (test P h T))))

noncomputable def factor (P : ZP) (h : P.Valid) (T : ℕ) :=
  500000*(box P.width).bound*(500000*(draw P T).bound*(500000*(copyInput P T).bound*
    (500000*(Carry.onFirstFactor (room P T)*(500000*(clip (Sw P)).bound))*(test P h T).bound)))

theorem cost (P : ZP) (h : P.Valid) (T : ℕ) (A : Machine) :
    (solve P h T A).M.cost ≤ factor P h T * A.cost := by
  apply (solve P h T A).cost.trans
  change 500000*_*(500000*_*(500000*_*(500000*(Carry.onFirstFactor _*(500000*A.cost*_))*_))) ≤ _
  unfold factor
  apply le_of_eq; ac_rfl

theorem accepted (P : ZP) [NeZero P.q] (h : P.Valid) (T : ℕ) (b : ZMod P.q) (s z : Wd)
    (hs : s.length=T) (hz : z.length ≤ Sw P) :
    (test P h T).M.run (encodeTuple [z,encoding P b,s]) =
      PMF.pure (if z = Schnorr.sc P b.val then Schnorr.sc P (b-(val s : ZMod P.q)).val else []) := by
  have hu : (encoding P b).length = P.width := by simp [elt_bits]
  rw [test,followed _ _ _ _ (checkInput_run _ _ _ _ _ hz hu.le hs.le)]
  have hc := carried (room P T) (verify P h) _ _ [z,s] (by
    simp [room,checkArg,encodeTuple_cons,encodeTuple_nil,length_grp,hu,hs];omega) (verify_run P h b z)
  rw [followed _ _ _ _ hc,postCheck,followed _ _ _ _ (correctInput_run _ _ _ _ _ hz hs.le)]
  by_cases he : z = Schnorr.sc P b.val
  · subst z
    simp only [decide_true,ite_true]
    have hh := carried (room P T) (correct P h T) _ _ [[true]] (by
      simp [room,encodeTuple_cons,encodeTuple_nil,length_sc,hs];omega) (correct_run P h T b s hs)
    rw [followed _ _ _ _ hh,release_run _ _ _ _ (length_sc _).le];rfl
  · simp only [he,decide_false,ite_false,Bool.false_eq_true]
    have hh' := correct_run P h T 0 s hs
    simp only [ZMod.val_zero] at hh'
    have hh := carried (room P T) (correct P h T) _ _ [[false]] (by
      simp [room,encodeTuple_cons,encodeTuple_nil,length_sc,hs];omega) hh'
    rw [followed _ _ _ _ hh,release_run _ _ _ _ (length_sc _).le];rfl

def result (P : ZP) [NeZero P.q] (a : ZMod P.q) (s w : Wd) :=
  if w = Schnorr.sc P (a+(val s : ZMod P.q)).val then Schnorr.sc P a.val else []

theorem query_run (P : ZP) (T : ℕ) (A : Machine) (x s : Wd)
    (hx : x.length=P.width) (hs : s.length=T) :
    (query P T A).M.run (encodeTuple [x,x,s]) = (A.run x).map fun w =>
      encodeTuple [Glue.cut (Sw P) id [] w,x,s] := by
  rw [query,first,frame_append x [x,s],Carry.run_onFirst _ _ _ _ (by
    simp [room,encodeTuple_cons,encodeTuple_nil,hx,hs];omega),ShamirRoot.seq,Machine.run_andThenLin]
  change PMF.map _ ((A.run x).bind ((truncMP (Sw P)).run)) = _
  rw [PMF.map_bind,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w _
  rw [run_truncMP,PMF.pure_map,frame_append]
  simp only [Function.comp_apply,frame_append]

theorem law (P : ZP) [NeZero P.q] (h : P.Valid) (T : ℕ) (A : Machine) (a : ZMod P.q) :
    (solve P h T A).M.run (encoding P a) =
      (uniformWord T).bind fun s => (A.run (encoding P (a+(val s : ZMod P.q)))).map (result P a s) := by
  have len (v : ZMod P.q) : (encoding P v).length = P.width := by simp [elt_bits]
  rw [solve,followed _ _ _ _ (RevocationTree.Device.frame_run P.width _ (len _).le)]
  rw [ShamirRoot.seq,Machine.run_andThenLin,(randomize P h T a).2,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro s hs'
  have hs := BitString.length_of_mem_support_uniformList hs'
  let b := a+(val s : ZMod P.q)
  dsimp only [Function.comp_apply]
  rw [followed _ _ _ _ (copyInput_run P T (encoding P b) s (len _).le hs.le),
    ShamirRoot.seq,Machine.run_andThenLin,query_run _ _ _ _ _ (len _) hs,PMF.bind_map,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  let z := Glue.cut (Sw P) id [] w
  have hz : z.length ≤ Sw P := by dsimp [z,Glue.cut];split_ifs <;> simp_all
  dsimp only [Function.comp_apply]
  rw [accepted P h T b s z hs hz]
  have hne : Schnorr.sc P b.val ≠ [] := by intro he;have hl := length_sc (P:=P) b.val;rw [he] at hl;simp [Sw] at hl
  have he : z = Schnorr.sc P b.val ↔ w = Schnorr.sc P b.val := by
    dsimp [z,Glue.cut];split_ifs with hh
    · rfl
    · constructor
      · exact fun hz => (hne hz.symm).elim
      · intro hw';subst w;simp [length_sc] at hh
  simp [result,he,b]

instance descNonzero (P : ZP) [NeZero P.q] : NeZero P.desc.q := inferInstanceAs (NeZero P.q)

theorem sampled (T q : ℕ) [NeZero q] :
    (uniformWord T).map (fun s => (val s : ZMod q)) = LogShift.shifts T q := by
  change ((BitString.uniformList T).map ((Nat.cast : ℕ → ZMod q) ∘ val)) = _
  rw [← PMF.map_comp,DHM.map_val_uniformList,LogShift.shifts,ProbComp.eval_sampleModNat,PMF.map_comp,PMF.map_comp]
  congr 1;funext x;exact (ZMod.natCast_mod ..).symm

private theorem shifted {q : ℕ} [NeZero q] (a : ZMod q) (K : ZMod q → PMF Bool) :
    (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind (fun s => K (a+s)) =
      (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind K := by
  have hrot := Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.addLeft a)
  conv_rhs => rw [← hrot,PMF.bind_map]
  rfl

theorem performance (P : ZP) [NeZero P.q] (h : P.Valid) (T : ℕ) (A : Machine) (a : ZMod P.q) :
    (solve P h T A).M.cost ≤ factor P h T * A.cost ∧
    (∀ w ∈ ((solve P h T A).M.run (encoding P a)).support, w=[] ∨ w=Schnorr.sc P a.val) ∧
    |prob ((solve P h T A).M.run (encoding P a)) (· = Schnorr.sc P a.val) -
      prob (LogShift.reference P.desc A) (· = true)| ≤ (P.q : ℝ)/2^T := by
  refine ⟨cost ..,?_,?_⟩
  · intro w hw
    rw [law] at hw
    obtain ⟨s,_,hw⟩ := (PMF.mem_support_bind_iff ..).mp hw
    obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
    unfold result;split <;> simp
  · let action := fun s : ZMod P.q => LogShift.trials P.desc A (a+s)
    have hs := Cslib.Probability.closeTo_of_dist_le_ofReal (ProbComp.dist_map_natCast_eval_sampleModNat_le T P.q)
    have hb := Cslib.Probability.CloseTo.abs_toReal_sub_le (by positivity : 0 ≤ (P.q : ℝ)/2^T)
      (hs.bind_left action) {b | b = true}
    have hc : ((solve P h T A).M.run (encoding P a)).map (fun z => decide (z=Schnorr.sc P a.val)) =
        (LogShift.shifts T P.q).bind action := by
      rw [law,← sampled,PMF.bind_map,PMF.map_bind]
      apply Probability.PMF.bind_congr_on_support
      intro s _
      rw [PMF.map_comp]
      change _ = (A.run (encoding P (a+(val s : ZMod P.q)))).map _
      congr 1;funext w
      have hne : [] ≠ Schnorr.sc P a.val := by
        intro e;have l := length_sc (P:=P) a.val;rw [← e] at l;simp [Sw] at l
      change decide (result P a s w = Schnorr.sc P a.val) = decide (w = Schnorr.sc P (a+(val s : ZMod P.q)).val)
      by_cases hw : w = Schnorr.sc P (a+(val s : ZMod P.q)).val <;> simp [result,hw,hne]
    have hu : (Cslib.Probability.PMF.uniformOfFintype (ZMod P.q)).bind action = LogShift.reference P.desc A := by
      exact shifted a (fun b : ZMod P.q => LogShift.trials P.desc A b)
    change |prob ((LogShift.shifts T P.q).bind action) (· = true) -
      prob ((Cslib.Probability.PMF.uniformOfFintype (ZMod P.q)).bind action) (· = true)| ≤ _ at hb
    rw [← hc,hu] at hb
    have hprob (μ : PMF Wd) : prob (μ.map fun z => decide (z=Schnorr.sc P a.val)) (· = true) =
        prob μ (· = Schnorr.sc P a.val) := by
      rw [prob,PMF.toOuterMeasure_map_apply];congr 2;ext x;simp
    simpa only [hprob] using hb

end Foundations.LogFieldSolver
