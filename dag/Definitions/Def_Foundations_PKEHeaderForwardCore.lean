import Definitions.Def_Foundations_PKEHeaderEncSave

/-! Shared compiler for both CCA forwarding channels. An empty request port
returns the prepared local answer. A nonempty port sends one framed request,
bounds the host reply and executes the postprocessing program. -/
namespace Foundations.PKE.HeaderForwardCore
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib ElGamalM EtMR MRoutine
open HybridRelay (viewM AtStore atView atQuery atPrefix thenPure thenDraw Call)
open HeaderEncCall (staged)
open HeaderDriver (Word)

noncomputable def path (M : Machine) (o : Fin 2) (post : Prog 42) :=
  (queryPhase o (eQ M)).seq (viewM M post)
noncomputable def body (M : Machine) (o : Fin 2) (post : Prog 42) :=
  MultiTapePTM.branch (eW M 36) (path M o post) (MultiTapePTM.ofDeterministic (Tape.haltTM (nT M)))
noncomputable def bodyTime (post : Prog 42) (B C : ℕ) := queryTime B C + timeBoundT post (fun _ => B) + 1 + 1

noncomputable def routine (M : Machine) (o : Fin 2) (pre post : Prog 42) (Q B C : ℕ) :=
  fwdF (((takePhase (Op:=Fin 2) Q (eT M)).seq (viewM M pre)).seq (body M o post))
    (takeTime Q + timeBoundT pre (fun _ => B) + bodyTime post B C)

theorem preparePhase (M : Machine) (pre : Prog 42) (Q B : ℕ) (w st : Word)
    (hf : pre.LoopFree ∧ pre.CoinFree) (hw : w.length≤Q) (hQ : Q≤B) (hs : st.length≤B) :
    AtStore ((takePhase (Op:=Fin 2) Q (eT M)).seq (viewM M pre))
      (takeTime Q + timeBoundT pre (fun _ => B)) (G M w (lv [] st))
      (pure (G M w (pre.run (HeaderGate.input w st)))) :=
  thenPure (atPrefix M Q w st (by omega)) (atView M pre hf.1 hf.2 B w _
    (fits_upd (fits_lv (by simp) hs) 39 (hw.trans hQ)))

theorem local_runs {S : Type} (M : Machine) (o : Fin 2) (pre post : Prog 42) (Q B C : ℕ)
    (O : Fin 2 × Word → StateT S PMF Word) (w st ans st' : Word)
    (hf : pre.LoopFree ∧ pre.CoinFree) (hw : w.length≤Q) (hQ : Q≤B) (hs : st.length≤B)
    (h : pre.run (HeaderGate.input w st)=lv ans st') :
    Relay.FwdRuns O (routine M o pre post Q B C) (Inline.layout w [] st)
      (fun t => PMF.pure (Inline.layout w ans st',t)) := by
  have hp := preparePhase M pre Q B w st hf hw hQ hs
  rw [h] at hp
  let v := G M w (lv ans st')
  have hb : AtStore (body M o post) (bodyTime post B C) v (pure v) := by
    apply MultiTapePTM.RunsWords.branch_nil _ _ (by simp [v,lv])
    exact (Tape.runsWords_of_runFrom (Tape.haltTM_runFrom [] v [])).mono (by omega)
  have hh := thenPure hp hb
  have hh' := fwdRuns_of_sruns O _ _ (P:=fun s => s=G M w (lv [] st)) (F:=fun _ => pure v)
    (by rintro _ rfl;exact hh) _ rfl
  simpa only [routine,v,←layout_G,ProbOracleComp.runWith_pure] using hh'

theorem forward_runs {S : Type} (M : Machine) (o : Fin 2) (pre post : Prog 42) (Q B C : ℕ)
    (O : Fin 2 × Word → StateT S PMF Word) (w st d req : Word) (out state : Word → Word)
    (hf : pre.LoopFree ∧ pre.CoinFree) (hg : post.LoopFree ∧ post.CoinFree)
    (hw : w.length≤Q) (hQ : Q≤B) (hs : st.length≤B) (hC : C≤B) (hr : req.length≤B)
    (hp : pre.run (HeaderGate.input w st)=staged st d req C)
    (fit : Fits (staged st d req C) (fun _ => B))
    (save : ∀ c : Word,c.length≤C → post.run (Function.update (staged st d req C) 37 c)=lv (out c) (state c))
    (hO : ∀ t,∀ r∈(O (o,req) t).support,r.1.length≤C) :
    Relay.FwdRuns O (routine M o pre post Q B C) (Inline.layout w [] st)
      (fun t => (O (o,req) t).map fun r => (Inline.layout w (out r.1) (state r.1),r.2)) := by
  let v := staged st d req C
  let f := fun r : Word => G M w (lv (out (r.take C)) (state (r.take C)))
  let g : Store (nT M) → Call (n:=nT M) := fun z => pure (G M w (lv (out (z (eW M 37))) (state (z (eW M 37)))))
  have hpre := preparePhase M pre Q B w st hf hw hQ hs
  rw [hp] at hpre
  have query := atQuery M o C B w req v (by simp [v,staged]) hr (by simp [v,staged,lv]) (by simp [v,staged,lv])
  have hpath : AtStore (path M o post) (queryTime B C + timeBoundT post (fun _ => B)) (G M w v)
      (f <$> ProbOracleComp.query (o,req)) := by
    have h := thenDraw (ProbOracleComp.query (o,req)) (fun r : Word => G M w (Function.update v 37 (r.take C)))
      g query (m':=viewM M post) (by
        intro r
        have hr := List.length_take_le C r
        have h := atView M post hg.1 hg.2 B w _ (fits_upd fit 37 (hr.trans hC))
        rw [save _ hr] at h
        simpa [g,v] using h)
    simpa [path,g,f,bind_pure_comp] using h
  have hb : AtStore (body M o post) (bodyTime post B C) (G M w v) (f <$> ProbOracleComp.query (o,req)) := by
    apply MultiTapePTM.RunsWords.branch_ne_nil _ _ (by simp [v,staged,MultiTapeTM.frame])
    exact hpath.mono (by omega)
  have hh := thenPure hpre hb
  have hh' := fwdRuns_of_sruns O _ _ (P:=fun z => z=G M w (lv [] st)) (F:=fun _ => f <$> ProbOracleComp.query (o,req))
    (by rintro _ rfl;exact hh) _ rfl
  have law (t : S) : ProbOracleComp.runWith O (f <$> ProbOracleComp.query (o,req)) t =
      (O (o,req) t).map fun r => (Inline.layout w (out r.1) (state r.1),r.2) := by
    rw [ProbOracleComp.runWith_map,ProbOracleComp.runWith_query]
    apply Probability.PMF.map_congr_on_support
    intro r hr
    simp [Prod.map,f,List.take_of_length_le (hO t r hr),layout_G]
  rw [funext law] at hh'
  simpa only [routine,←layout_G] using hh'

end Foundations.PKE.HeaderForwardCore
