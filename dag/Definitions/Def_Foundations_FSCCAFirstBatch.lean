import Definitions.Def_Foundations_FSCCAPublicReplay

/-! # Secret-independent saved prefixes up to the first legal parallel-CCA batch
A single public run samples the entire sequence of prefixes before the request.
It stops before the decryption oracle is invoked. Its joint law captures the
same batch and the same ordered frames as the real native experiment, including
the branch that issues no legal batch. -/
namespace Foundations.FSCCAFirstBatch
open SigabaNeo Cslib ROM FSSavedRun FSCCASaved FSCCAPublicReplay FiatShamirROMParallelCCA

variable (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (pk : Word)
variable {α : Type}

abbrev Log (α : Type) := Seen × List (Frame Query St α)
noncomputable def before (fr : Frame Query St α) : Bool := (capture fr.1.1 fr.1.2.1).isNone

noncomputable def summary (r : History Query St α) : Log α := (r.1.2.2,r.2.takeWhile before)

noncomputable def stop : Split.Prog Query Word α → Session → PMF (Log α)
  | .pure _,_ => PMF.pure (none,[])
  | .liftBind (.inl n) k,s => (ProbComp.unifOracle n).bind fun r => stop (k r) s
  | .liftBind (.inr q) k,s => match capture q (s,none) with
    | some xs => PMF.pure (some xs,[])
    | none => (handler h p I b pk dummy q s).bind fun r =>
        (stop (k r.1) r.2).map fun l => (l.1,((q,(s,none),k),r.1)::l.2)

theorem captured (L : Batch) (P : Split.Prog Query Word α) (s : Session) (xs : List Word) :
    (walk (observed h p I b pk L) P (s,some xs)).map summary=PMF.pure (some xs,[]) := by
  induction P using PFunctor.FreeM.recOn generalizing s with
  | pure a => simp [walk,summary]
  | liftBind op k ih =>
    cases op with
    | inl n => simp only [walk,PMF.map_bind,ih,PMF.bind_const]
    | inr q =>
      simp only [walk,observed,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def,capture]
      have eq (r : Word × Session) :
          (walk (observed h p I b pk L) (k r.1) (r.2,some xs)).map
            (fun hst => ((hst.1.2.2,[]) : Log α))=PMF.pure (some xs,[]) := by
        have z := congrArg (PMF.map (fun l : Log α => ((l.1,[]) : Log α))) (ih r.1 r.2)
        simpa only [PMF.map_comp,Function.comp_def,summary,PMF.pure_map] using z
      simpa only [summary,List.takeWhile_cons,before,capture,Option.isNone_some,Bool.false_eq_true,if_false,eq,PMF.bind_const]

theorem joint (L : Batch) (P : Split.Prog Query Word α) (s : Session) :
    (walk (observed h p I b pk L) P (s,none)).map summary = stop h p I b pk P s := by
  induction P using PFunctor.FreeM.recOn generalizing s with
  | pure a => simp [walk,stop,summary]
  | liftBind op k ih =>
    cases op with
    | inl n => simp only [walk,stop,PMF.map_bind,ih]
    | inr q =>
      cases cap : capture q (s,none) with
      | some xs =>
        rw [stop,cap]
        simp only [walk,observed,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def,cap]
        have eq (r : Word × Session) :
            (walk (observed h p I b pk L) (k r.1) (r.2,some xs)).map
              (fun hst => ((hst.1.2.2,[]) : Log α))=PMF.pure (some xs,[]) := by
          have z := congrArg (PMF.map (fun l : Log α => ((l.1,[]) : Log α))) (captured h p I b pk L (k r.1) r.2 xs)
          simpa only [PMF.map_comp,Function.comp_def,summary,PMF.pure_map] using z
        simp only [summary,List.takeWhile_cons,before,cap,Option.isNone_some,Bool.false_eq_true,if_false,eq,PMF.bind_const]
      | none =>
        have same : handler h p I b pk L q s=handler h p I b pk dummy q s := by
          by_cases e : q.1=1
          · have bad : legal s q.2=none := by simpa [capture,e] using cap
            simp [handler,e,bad]
          · simp [handler,e]
        simp only [walk,stop,observed,cap,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def,same]
        apply congrArg (PMF.bind _)
        funext r
        have eq := congrArg (PMF.map (fun l : Log α => (l.1,((q,(s,none),k),r.1)::l.2))) (ih r.1 r.2)
        simpa only [PMF.map_comp,Function.comp_def,summary,List.takeWhile_cons,before,cap,Option.isNone_none,if_true] using eq

end Foundations.FSCCAFirstBatch
