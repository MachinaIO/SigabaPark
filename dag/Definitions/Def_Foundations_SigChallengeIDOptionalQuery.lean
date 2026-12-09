import Definitions.Def_Foundations_SigChallengeIDDispatchPort

/-! # Compiling a packet-dependent primitive call
The preprocessor writes a nonblank flag and a framed query with a reply budget.
A rejection takes the local branch without accessing the challenger.
-/
namespace Foundations.SigChallengeIDOptionalQuery
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open SigChallengeIDControlPorts (W)
variable {ops : ℕ}

def pins : Fin 3 ↪ Fin 24 := ⟨fun i => ⟨20+i.val,by omega⟩,by intro i j e;apply Fin.ext;have := congrArg (fun x : Fin 24 => x.val) e;dsimp at this;omega⟩
noncomputable def localM (ops : ℕ) (P : Prog 24) := liftOps (ops':=ops) (XProg.prog P).compile
def ticks (P : Prog 24) (B : ℕ) := RejectionForward.work P.pcount B

theorem local_run (P : Prog 24) (lf : P.LoopFree) (cf : P.CoinFree) (B : ℕ) :
    SRuns (localM ops P) (ticks P B) (fun s => Fits s (fun _ => B)) (fun s => pure (P.run s)) := by
  have h := SRuns.lift (ops':=ops) (srunsProg (.prog P) (wf_of_lf P lf) (fun _ => B))
  apply GGMRoutine.sruns_congr (h.mono (timeBoundT_le_pcount P lf _ (fun _ => le_refl B)) (fun _ h => h))
  intro s _ σ O u
  simp [XProg.denote,ProbOracleComp.runWith_sample,denote_eq_run_of_coinFree _ cf,ProbOracleComp.runWith_pure]

noncomputable def routine (op : Fin ops) (P F : Prog 24) (Q L B : ℕ) :=
  let mid := MultiTapePTM.branch 19 (queryPhase op pins) (localM ops (Prog.nop 20))
  fwdF (((localM ops P).seq mid).seq (localM ops F))
    (ticks P B+(max (queryTime Q L) (ticks (Prog.nop 20) B)+1)+ticks F B)

def Enabled (s : Store 24) (q : W) (Q L : ℕ) :=
  s (pins tIn)=MultiTapeTM.frame q ++ List.replicate L true ∧ q.length≤Q ∧ s (pins tOut)=[] ∧ s (pins 2)=[]

theorem runs {U : Type} (O : Fin ops × W → StateT U PMF W) (op : Fin ops)
    (P F : Prog 24) (Q L B : ℕ) (s : Store 24) (q : W)
    (pre : P.LoopFree ∧ P.CoinFree) (post : F.LoopFree ∧ F.CoinFree)
    (fit : Fits s (fun _ => B)) (midFit : Fits (P.run s) (fun _ => B))
    (en : (P.run s) 19≠[] → Enabled (P.run s) q Q L)
    (replyFit : ∀ w : W,w.length≤L → Fits (Function.update (P.run s) (pins tOut) w) (fun _ => B)) :
    let z := P.run s
    Relay.FwdRuns O (routine op P F Q L B) s (fun u =>
      if z 19=[] then PMF.pure (F.run z,u) else (O (op,q) u).map
        (fun r => (F.run (Function.update z (pins tOut) (r.1.take L)),r.2))) := by
  let z := P.run s
  let T := max (queryTime Q L) (ticks (Prog.nop 20) B)
  have call := (srunsQuery op pins L Q (fun _ => q)).mono (Nat.le_max_left _ (ticks (Prog.nop 20) B))
    (P':=fun v => Enabled v q Q L) (fun _ h => h)
  have skip := (local_run (ops:=ops) (Prog.nop 20) trivial rfl B).mono (Nat.le_max_right (queryTime Q L) _)
    (P':=fun v => Fits v (fun _ => B)) (fun _ h => h)
  have mid := SRuns.branch 19 call skip
  have p := (local_run (ops:=ops) P pre.1 pre.2 B).mono le_rfl (P':=fun v => v=s) (fun _ e => e ▸ fit)
  have pm := p.seq mid (by intro v ev y hy;subst v;obtain rfl := supp_pure hy;exact ⟨en,fun _ => midFit⟩)
  have all := pm.seq (local_run F post.1 post.2 B) (by
    intro v ev a ha;subst v
    obtain ⟨y,hy,ha⟩ := supp_bind ha
    obtain rfl := supp_pure hy
    split at ha
    · obtain rfl := supp_pure ha;simpa [run_nop] using midFit
    · obtain ⟨w,_,rfl⟩ := supp_map ha
      exact replyFit _ (List.length_take_le ..))
  have physical := fwdRuns_of_sruns O _ _ all s rfl
  convert physical using 1 <;> try rfl
  funext u
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,PMF.pure_bind]
  split <;> simp [ProbOracleComp.runWith_pure,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,PMF.map_comp,
    Function.comp_def,run_nop,z, *]
  exact (PMF.bind_pure_comp ..).symm

end Foundations.SigChallengeIDOptionalQuery
