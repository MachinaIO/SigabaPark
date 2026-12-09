import Definitions.Def_Foundations_SigChallengeIDHostInvariant

/-! # Executing the session tape programs in their physical 24-tape bank -/
namespace Foundations.SigChallengeIDBank
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP MRoutine ElGamalM
open SigChallengeIDControlPorts (W)
open SigChallengeIDPacketRetirement (halves lo zero)
open SigChallengeIDJournalFrame (outer)
open SigChallengeIDHostFamily (localPort)

theorem layout (q a st : W) : halves (outer q a st) zero=Inline.layout (m:=21) q a st := by
  funext i;fin_cases i <;> rfl

theorem lookup (s b : Store 12) (i : Fin 12) : halves s b (lo i)=s i := by simp [halves,lo,i.isLt]

theorem update (s b : Store 12) (i : Fin 12) (w : W) :
    Function.update (halves s b) (lo i) w=halves (Function.update s i w) b := by
  funext j
  by_cases hj : j.val<12
  · let k : Fin 12 := ⟨j.val,hj⟩
    change Function.update (halves s b) (lo i) w (lo k)=_
    by_cases e : k=i
    · subst i;change _=halves (Function.update s k w) b (lo k);rw [lookup,Function.update_self,Function.update_self]
    · have ne : lo k≠lo i := fun eq => e (Fin.ext (congrArg (fun x : Fin 24 => x.val) eq))
      rw [Function.update_of_ne ne];change _=halves (Function.update s i w) b (lo k)
      rw [lookup,lookup,Function.update_of_ne e]
  · have ne : j≠lo i := by rintro rfl;exact hj i.isLt
    simp [Function.update_of_ne ne,halves,hj]

theorem mapped (P : Prog 12) (lf : P.LoopFree) (s b : Store 12) :
    (P.map lo).law (halves s b)=(P.law s).map (fun t => halves t b) := by
  induction P generalizing s with
  | prim p =>
    simp only [Prog.map,law_prim,PMF.pure_map]
    exact congrArg PMF.pure (SigChallengeIDPacketRetirement.left (.prim p) s b)
  | coin i =>
    simp only [Prog.map,GlueP.law_coin',PMF.map_comp,Function.comp_def,update]
  | seq P Q h₁ h₂ =>
    simp only [Prog.map,law_seq,h₁ lf.1,PMF.bind_map,PMF.map_bind,Function.comp_def]
    apply congrArg;funext t;exact h₂ lf.2 t
  | ifBlank i P Q h₁ h₂ =>
    simp only [Prog.map,law_ifBlank,lookup];split <;> first | exact h₁ lf.1 s | exact h₂ lf.2 s
  | ifBit i P Q h₁ h₂ =>
    simp only [Prog.map,law_ifBit,lookup];split <;> first | exact h₁ lf.1 s | exact h₂ lf.2 s
  | loop i P ih => exact False.elim lf

theorem local_runs {U : Type} (O : Fin 2 × W → StateT U PMF W) (P : Prog 24) (lf : P.LoopFree)
    (B : ℕ) (q st : W) (hq : q.length≤B) (hs : st.length≤B) :
    Relay.FwdRuns O (localPort P B) (Inline.layout q [] st)
      (fun u => (P.law (Inline.layout q [] st)).map fun t => (t,u)) := by
  let v := Inline.layout (m:=21) q [] st
  have fit : Fits v (fun _ => B) := by intro i;simp only [v,Inline.layout];split_ifs <;> simp_all
  have h := SRuns.lift (ops':=2) (srunsProg (.prog P) (wf_of_lf _ lf) (fun _ => B))
  have cert := h.mono (show (XProg.prog P).timeBoundT (fun _ => B)≤RejectionForward.work P.pcount B from
    timeBoundT_le_pcount P lf _ (fun _ => le_refl B)) (P':=fun x => x=v) (fun _ e => e ▸ fit)
  simpa only [localPort,SigChallengeIDOptionalQuery.localM,XProg.denote,ProbOracleComp.runWith_sample,Prog.law,v] using fwdRuns_of_sruns O _ _ cert v rfl

theorem twelve {U : Type} (O : Fin 2 × W → StateT U PMF W) (P : Prog 12) (lf : P.LoopFree)
    (B : ℕ) (q st : W) (hq : q.length≤B) (hs : st.length≤B) :
    Relay.FwdRuns O (localPort (P.map lo) B) (Inline.layout q [] st)
      (fun u => (P.law (outer q [] st)).map fun t => (halves t zero,u)) := by
  have law := local_runs O (P.map lo) ((SigChallengeIDHostFamily.mapped lo P).1.mpr lf) B q st hq hs
  rw [←layout,mapped P lf] at law
  simpa only [PMF.map_comp,Function.comp_def,layout] using law

theorem six {U : Type} (O : Fin 2 × W → StateT U PMF W) (P : Prog 6) (lf : P.LoopFree) (cf : P.CoinFree)
    (B : ℕ) (q st a newSt : W) (hq : q.length≤B) (hs : st.length≤B)
    (run : P.run (SigChallengeIDControlPorts.tapes q [] st)=SigChallengeIDControlPorts.tapes q a newSt) :
    Relay.FwdRuns O (localPort (SigChallengeIDHostFamily.extend P) B) (Inline.layout q [] st)
      (fun u => PMF.pure (Inline.layout q a newSt,u)) := by
  let S := P.map SigChallengeIDJournalAllocate.emb
  have law := twelve O S ((SigChallengeIDJournalAllocate.lf_map P).2 lf) B q st hq hs
  have e := SigChallengeIDSharedOpenPorts.lift_run P q [] st a newSt run
  simpa only [S,SigChallengeIDHostFamily.extend,law_eq_run_of_coinFree _ ((SigChallengeIDJournalAllocate.cf_map P).trans cf),e,PMF.pure_map,layout] using law

end Foundations.SigChallengeIDBank
