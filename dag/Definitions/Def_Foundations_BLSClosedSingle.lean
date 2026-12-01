import Definitions.Def_Foundations_BLSSingleCapacity

/-! # The single closed co-CDH machine for ordinary BLS -/
namespace Foundations.BLSClosedSingle
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape.Prog Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition
open BLSSingleCapacity BLSQuotaRefinement BLSQuotaMachine
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)

def V (A : Machine 2) := A.time+1
def width (L : ℕ) (A : Machine 2) := L+V A

noncomputable def stages (R : Message code) (Q t L : ℕ) (A : Machine 2) : BLSClosedDriver.Stages 2 :=
  let W := width L A
  let B := packet P Q W A.time (V A)
  let call := fun j : Fin 2 => (BLSFuelMachine.wrap B (handler P R (decide (j=1)) Q t W A.time B).M).M
  let terminal := (BLSTerminalMachine.machine P R Q t W A.time B).M
  ⟨BLSAccess.setup A.time (BLSChallengeInstall.machine (n P) (k P) Q),
    Fin.lastCases (BLSAccess.fetch B).M call, (BLSAccess.finish B terminal).M,
    k P,cap P Q W A.time, k P+n P⟩

noncomputable def machine (R : Message code) (Q t L : ℕ) (A : Machine 2) :=
  BLSClosedDriver.machine (stages P code R Q t L A) A

noncomputable def O (a b : Scalar P) (Q t : ℕ) (q : Fin 3 × Word) :
    StateT (ℕ × S (I:=I) P) PMF Word :=
  Fin.lastCases (fun s => PMF.pure (P.val.g2 a.val,s)) (fun j => guarded P code a b Q t (j,q.2)) q.1

theorem local_port (R : Message code) (Q t L : ℕ) (A : Machine 2) (bound : ∀ i,(code i).length ≤ L)
    (a b : Scalar P) (j : Fin 3) (q : Word) (s : ℕ × S (I:=I) P)
    (hq : q.length ≤ V A) (hs : inv P A.time s) :
    ((stages P code R Q t L A).ports j).run (encodeTuple [q,enc P code a b Q s]) =
      (O P code a b Q t (j,q) s).map (fun z => encodeTuple [z.1,enc P code a b Q z.2]) := by
  let W := width L A
  let B := packet P Q W A.time (V A)
  have hL (i : I) : (code i).length ≤ W := (bound i).trans (Nat.le_add_right ..)
  have he := cap_len P code a b Q W A.time s hL hs
  have hb : (encodeTuple [q,enc P code a b Q s]).length ≤ B := by simp only [PRFMAC.length_two,B,packet];omega
  refine Fin.lastCases ?_ (fun o => ?_) j
  · simp only [stages,Fin.lastCases_last,O,PMF.pure_map]
    exact BLSAccess.fetch_run _ _ _ _ _ _ _ _ hb
  · simp only [stages,Fin.lastCases_castSucc,O]
    obtain ⟨g,st⟩ := s
    apply Eq.trans (BLSFuelMachine.run (S:=S (I:=I) P) B (handler P R (decide (o=1)) Q t W A.time B).M (encode P code (P.val.g2 a.val) (P.val.g1 a.val) (P.val.g1 b.val) Q)
      g st q (step P code a b Q t (o,q) st) hb (by
      intro _
      have hn : st.2.length ≤ A.time := by unfold inv at hs;dsimp only at hs;omega
      have hl := inner_len P code a b Q W A.time st hL hn
      exact port_law P code R Q t W A.time B a b (P.val.g2 a.val) o q st
        (hq.trans (Nat.le_add_left ..)) hn (fun x _ => hL x.1) (by
          simp only [PRFMAC.length_two,B,packet,cap];omega)))
    cases g <;> simp [BLSSingleCapacity.guarded,BLSFuel.port,BLSFuel.guard,enc,PMF.map_comp,Function.comp_def]

theorem instance_run (R : Message code) (Q t L : ℕ) (A : Machine 2) (bound : ∀ i,(code i).length ≤ L)
    (a b : Scalar P) :
    (machine P code R Q t L A).run (P.val.g1 a.val++P.val.g2 a.val++P.val.g1 b.val) =
      BLSOnlineReduction.solve P code (BLSBoundedReduction.entries P Q t) Q A (point P a.val)
        (point P b.val) (P.val.g2 a.val) := by
  let init : ℕ × S (I:=I) P := (A.time,[],[])
  let r := stages P code R Q t L A
  let pk := P.val.g2 a.val
  let W := width L A
  let B := packet P Q W A.time (V A)
  let E := enc P code a b Q
  have initial : inv P A.time init := by simp [init,inv]
  have hL (i : I) : (code i).length ≤ W := (bound i).trans (Nat.le_add_right ..)
  have hp : pk.length=k P := BLSReference.g2_len .. 
  have install : r.setup.run (P.val.g1 a.val++pk++P.val.g1 b.val) = (PMF.pure init).map E := by
    rw [PMF.pure_map]
    exact BLSAccess.setup_run _ _ _ _ (BLSChallengeInstall.installed P Q a b)
  have exec := BLSClosedDriver.law r A _ (PMF.pure init) E (inv P A.time) (O P code a b Q t)
    install (by simpa using initial) (fun s => cap_len P code a b Q W A.time s hL)
    (fun j q s hq => local_port P code R Q t L A bound a b j q s (by change q.length ≤ 0+(A.time+1) at hq;simpa [V] using hq))
    (by
      intro j q s _ hs
      refine Fin.lastCases ?_ (fun o => ?_) j
      · intro z hz; simp only [O,Fin.lastCases_last,PMF.mem_support_pure_iff] at hz;subst z;exact ⟨hs,hp.le.trans (Nat.le_add_right ..)⟩
      · intro z hz
        obtain ⟨h₁,h₂⟩ := stable P code a b Q t A.time s hs (o,q) z (by simpa [O] using hz)
        exact ⟨h₁,h₂.trans (Nat.le_add_left ..)⟩)
    (by intro s _ z hz;simp only [O,Fin.lastCases_last,PMF.mem_support_pure_iff] at hz;subst z;exact hp.le)
  simp only [PMF.pure_bind,O,Fin.lastCases_last,Fin.lastCases_castSucc] at exec
  change (BLSClosedDriver.machine r A).run _ = _
  rw [exec,BLSSharedHost.single_law]
  let F := guarded P code a b Q t
  have erase := BLSFuel.run (step P code a b Q t) (fun _ => []) (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time pk).1 A.time (([],[]) : S (I:=I) P) le_rfl
  change (A.runWith F pk init).map BLSFuel.project = A.runWith (step P code a b Q t) pk ([],[]) at erase
  unfold BLSSharedHost.single
  change _ = (A.runWith (step P code a b Q t) pk ([],[])).bind _
  rw [←erase,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  have hs := ProbOracleComp.runWith_invariant F (inv P A.time)
    (fun q s h y s' hy => (stable P code a b Q t A.time s h q (y,s') hy).1)
    _ init initial z.1 z.2 hz
  have hw := Turing.MultiTapePTM.length_output_runOracle_le A.machine F A.time pk z.1 init z.2 hz
  have he := cap_len P code a b Q W A.time z.2 hL hs
  have hn : z.2.2.2.length ≤ A.time := by unfold inv at hs;omega
  have hl := inner_len P code a b Q W A.time z.2.2 hL hn
  change (BLSAccess.finish B _).M.run (encodeTuple [z.1,E z.2]) = _
  apply Eq.trans (BLSAccess.finish_run B (BLSTerminalMachine.machine P R Q t W A.time B).M z.1 (List.replicate z.2.1 true) (encode P code pk (P.val.g1 a.val) (P.val.g1 b.val) Q z.2.2) (by
    change (encodeTuple [z.1,enc P code a b Q z.2]).length ≤ B
    simp only [PRFMAC.length_two,B,packet,V];omega))
  apply BLSTerminalMachine.law P code R Q t W A.time B a z.1 pk (P.val.g1 b.val) _ _ hL hn
  simp only [PRFMAC.length_two,B,packet,cap,V]
  change (BLSQuotaPorts.state pk (P.val.g1 a.val) (P.val.g1 b.val) (quota Q z.2.2.1) (table P code z.2.2.2)).length ≤ _ at hl
  omega

open Classical in
noncomputable def success (R : Message code) (Q t L : ℕ) (A : Machine 2) : PMF Bool :=
  (Pairing.coCDHLaw P.val).bind fun (w,S) =>
    ((machine P code R Q t L A).run w).map fun v => decide (v ∈ S)

theorem challenger (R : Message code) (Q t L : ℕ) (A : Machine 2)
    (bound : ∀ i,(code i).length ≤ L) :
    success P code R Q t L A = BLSBoundedReduction.success P code Q t A := by
  classical
  unfold success BLSBoundedReduction.success Pairing.coCDHLaw
  simp only [BLSReference.scalar_law,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
    PMF.bind_bind,PMF.pure_bind,PMF.bind_map,Function.comp_def]
  apply congrArg (PMF.bind (BLSGroupROM.uniformScalar P))
  funext a
  apply congrArg (PMF.bind (BLSGroupROM.uniformScalar P))
  funext b
  rw [instance_run P code R Q t L A bound]
  have h₁ : (P.val.g1 a.val).length = 2*P.val.curve.width+1 := CurvePoint.point_len P.val.curve _
  have h₂ := BLSReference.g2_len P a.val
  have ra (x : ℕ) : BLSExtraction.readPoint P (P.val.g1 x) = point P x :=
    BLSExtraction.read_encoded P _ (point_reduced P x)
  have whole := List.length_append (as := P.val.g1 a.val) (bs := P.val.g2 a.val)
  unfold BLSBoundedReduction.onInput
  dsimp only
  rw [←h₁,←h₂,←whole,List.drop_append_length,ra,List.append_assoc,List.take_append_length,
    List.drop_append_length,List.take_append_length,ra]

theorem closed_security (R : Message code) (Q L : ℕ) (A : Machine 2) (bound : ∀ i,(code i).length ≤ L) :
    prob (BLSForgery.experiment P code Q A) (BLSMarking.eligible Q) ≤
      2.721*((Q:ℝ)+1)*((success P code R Q (BLSBoundedReduction.precision A.time) L A) true).toReal := by
  rw [challenger P code R _ _ _ A bound]
  exact BLSBoundedReduction.finite_challenger ..

/-- Exact local costs include the clocks and descriptions of all compiled services. -/
noncomputable def localResources (R : Message code) (Q t L : ℕ) (A : Machine 2) :=
  BLSClosedDriver.size ⟨2,by decide,stages P code R Q t L A,A⟩

theorem total_cost : ∃ K d : ℕ, ∀ {J : Type} [Fintype J] [DecidableEq J]
    (G : Certified.Params) (c : J ↪ Word) (R : Message c) (Q t L : ℕ) (A : Machine 2),
    (machine G c R Q t L A).cost ≤ K*(localResources G c R Q t L A+1)^d := by
  obtain ⟨K,d,h⟩ := BLSClosedDriver.total
  refine ⟨K,d,?_⟩
  intro J _ _ G c R Q t L A
  exact h ⟨2,by decide,stages G c R Q t L A,A⟩

end Foundations.BLSClosedSingle
