import Definitions.Def_Foundations_CramerShoup_RedCommitQuery

/-! # A complete machine–oracle–machine transaction

The first local machine returns a request and continuation. The second receives
the bounded reply followed by that continuation. The host state evolves only
at the external query. Both machines share the same enclosing work tapes.
-/
namespace Foundations.CSM.ExchangeRoutine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR ElGamalM
open QueryPhase
open LocalRoutine (buffered input load store)
variable (C : CramerShoup.Comp)

noncomputable def finish (ops : ℕ) (Mc N : Machine) (h : N.tapes ≤ Mc.tapes) (init : Bool) :=
  (work ops Mc N h).seq (view ops Mc (store C init).block.prog)

def finishTime (N : Machine) (B : ℕ) (init : Bool) :=
  machTime N + timeBoundT (store C init).block.prog (fun _ => B)

def finalView (init : Bool) (J w : List Bool) :=
  Prog.run (store C init).block.prog (Function.update (buffered J) 41 w)

noncomputable def draw (N : Machine) (x : List Bool) := PKE.HybridRelay.drawLocal N x

noncomputable def finishLaw {ops : ℕ} (Mc N : Machine) (init : Bool) (q J : List Bool) : Call (n := nT Mc) (ops := ops) :=
  (fun w => G Mc q (finalView C init J w)) <$> ProbOracleComp.sample (draw N J)

theorem at_finish (ops : ℕ) (Mc N : Machine) (h : N.tapes ≤ Mc.tapes) (init : Bool)
    (B : ℕ) (q J : List Bool) (hJ : J.length ≤ B) (hn : N.time ≤ B) :
    At (finish C ops Mc N h init) (finishTime C N B init) (G Mc q (buffered J))
      (finishLaw C Mc N init q J) := by
  let v := buffered J
  have hw := at_work ops Mc N h q v (by simp [v,buffered,lv])
  have hi : v 40 = J := by simp [v,buffered]
  rw [hi] at hw
  let g := fun z : Store (nT Mc) => (pure (G Mc q (Prog.run (store C init).block.prog (fun i => z (eW Mc i)))) : Call (ops := ops))
  have hf := thenSample (draw N J) _ g hw (by
    intro w hmem
    have hh := length_le_time_of_mem N J w hmem
    have fit := fits_upd (fits_upd (fits_lv (a := []) (w := []) (B := B) (by simp) (by simp)) 40 hJ) 41 (hh.trans hn)
    simpa only [g,G_comp] using at_view ops Mc _ (store C init).block.loops (store C init).block.coins B q
      (Function.update v 41 w) fit)
  simpa only [finish,finishTime,v,g,G_comp,finishLaw,finalView,← bind_pure_comp] using hf

def req (p : List Bool) := (peel p).1
def cont (p : List Bool) := (peel (peel p).2).1

def Good (p : List Bool) := ∃ a b : List Bool, p = encodeTuple [a,b] ∧ a.length < nn C ∧ b.length < nn C

noncomputable def continueLaw {ops : ℕ} (op : Fin ops) (Mc N : Machine) (init : Bool)
    (q p : List Bool) (lim : ℕ) : Call (n := nT Mc) (ops := ops) :=
  ProbOracleComp.query (op,req p) >>= fun a =>
    finishLaw C Mc N init q (MultiTapeTM.frame (a.take (CommitQuery.limit C lim)) ++ cont p)

noncomputable def mid {ops : ℕ} (op : Fin ops) (Mc N : Machine) (hn : N.tapes ≤ Mc.tapes) (init : Bool) (lim : ℕ) :=
  (CommitQuery.exchange C op Mc lim).seq (finish C ops Mc N hn init)

private theorem at_mid {ops : ℕ} (op : Fin ops) (Mc N : Machine) (hn : N.tapes ≤ Mc.tapes) (init : Bool)
    (B lim : ℕ) (q I p : List Bool) (hp : Good C p) (hI : I.length ≤ B)
    (hw : p.length ≤ B) (hspace : 4*nn C+4 ≤ B) (hN : N.time ≤ B) :
    At (mid C op Mc N hn init lim) (CommitQuery.clock C lim B + finishTime C N B init)
      (G Mc q (Function.update (buffered I) 41 p)) (continueLaw C op Mc N init q p lim) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := hp
  have hq := CommitQuery.at_exchange C op Mc lim B q I a b ha hb hI hw hspace
  let J := fun s : List Bool => MultiTapeTM.frame (s.take (CommitQuery.limit C lim)) ++ b
  let g := fun z : Store (nT Mc) => finishLaw C (ops := ops) Mc N init q (z (eW Mc 40))
  have h := thenReply op a (fun s => G Mc q (buffered (J s))) g hq (by
    intro s
    have hl := List.length_take_le (CommitQuery.limit C lim) s
    have hm : CommitQuery.limit C lim ≤ nn C := Nat.min_le_right .. 
    have hJ : (J s).length ≤ B := by simp only [J,List.length_append,length_frame]; omega
    simpa only [g,G_eW,buffered,Function.update_self] using at_finish C ops Mc N hn init B q (J s) hJ hN)
  simpa only [mid,continueLaw,req,cont,encodeTuple_cons,encodeTuple_nil,List.append_nil,peel_frame,peel_single,
    g,G_eW,buffered,Function.update_self,J] using h

noncomputable def engine {ops : ℕ} (op : Fin ops) (Mc M N : Machine) (hm : M.tapes ≤ Mc.tapes)
    (hn : N.tapes ≤ Mc.tapes) (L lim : ℕ) (init : Bool) :=
  (takePhase (Op := Fin ops) L (eT Mc)).seq ((view ops Mc (load C init).block.prog).seq
    ((work ops Mc M hm).seq (mid C op Mc N hn init lim)))

def clock (M N : Machine) (L lim B : ℕ) (init : Bool) :=
  takeTime L + (timeBoundT (load C init).block.prog (fun _ => B) +
    (machTime M + (CommitQuery.clock C lim B + finishTime C N B init)))

noncomputable def routine {ops : ℕ} (op : Fin ops) (Mc M N : Machine) (hm : M.tapes ≤ Mc.tapes)
    (hn : N.tapes ≤ Mc.tapes) (L lim B : ℕ) (init : Bool) :=
  fwdF (engine C op Mc M N hm hn L lim init) (clock C M N L lim B init)

theorem at_engine {ops : ℕ} (op : Fin ops) (Mc M N : Machine) (hm : M.tapes ≤ Mc.tapes)
    (hn : N.tapes ≤ Mc.tapes) (L lim B : ℕ) (init : Bool) (q st : List Bool)
    (hL : L+1 ≤ nn C) (hs : st.length ≤ nn C) (hspace : 4*nn C+4 ≤ B)
    (hI : (input init st (q.take (L+1))).length ≤ B)
    (hM : M.time ≤ B) (hN : N.time ≤ B)
    (good : ∀ p ∈ (M.run (input init st (q.take (L+1)))).support, Good C p) :
    let I := input init st (q.take (L+1))
    At (engine C op Mc M N hm hn L lim init) (clock C M N L lim B init) (G Mc q (lv [] st))
      (ProbOracleComp.sample (draw M I) >>= fun p => continueLaw C op Mc N init q p lim) := by
  intro I
  let x := q.take (L+1)
  have hx : x.length ≤ nn C := (List.length_take_le ..).trans hL
  apply thenPure (at_take ops Mc L q st)
  have pre := at_view ops Mc (load C init).block.prog (load C init).block.loops (load C init).block.coins B q
    (Function.update (lv [] st) 39 x) (fits_upd (fits_lv (by simp) (show st.length ≤ B by omega)) _ (by omega))
  rw [LocalRoutine.run_load C init st x hs hx] at pre
  apply thenPure pre
  let v := buffered I
  have hw := at_work ops Mc M hm q v (by simp [v,buffered,lv])
  rw [show v 40 = I by simp [v,buffered]] at hw
  let g := fun z : Store (nT Mc) => continueLaw C op Mc N init q (z (eW Mc 41)) lim
  have h := thenSample (draw M I) (fun r => G Mc q (Function.update v 41 r)) g hw (by
    intro p hp
    simpa only [g,G_eW,Function.update_self] using at_mid C op Mc N hn init B lim q I p
      (good p hp) hI ((length_le_time_of_mem M I p hp).trans hM) hspace hN)
  simpa only [g,G_eW,Function.update_self] using h

theorem runs_init {ops : ℕ} {S : Type} (O : Fin ops × List Bool → StateT S PMF (List Bool))
    (op : Fin ops) (Mc M N : Machine) (hm : M.tapes ≤ Mc.tapes) (hn : N.tapes ≤ Mc.tapes)
    (L lim B : ℕ) (q st : List Bool) (hL : L+1 ≤ nn C) (hs : st.length ≤ nn C)
    (hspace : 4*nn C+4 ≤ B) (hM : M.time ≤ B) (hN : N.time ≤ B)
    (good : ∀ p ∈ (M.run (q.take (L+1))).support, Good C p) :
    Relay.FwdRuns O (routine C op Mc M N hm hn L lim B true) (Inline.layout q [] st)
      (fun u => (M.run (q.take (L+1))).bind fun p => (O (op,req p) u).bind fun (a,u') =>
        (N.run (MultiTapeTM.frame (a.take (CommitQuery.limit C lim)) ++ cont p)).map
          fun w => (Inline.layout q [] w,u')) := by
  let w := q.take (L+1)
  have hi : w.length ≤ B := (List.length_take_le ..).trans (by omega)
  have he := at_engine C op Mc M N hm hn L lim B true q st hL hs hspace hi hM hN good
  let prog := ProbOracleComp.sample (draw M w) >>= fun p => continueLaw C op Mc N true q p lim
  have sr : SRuns (engine C op Mc M N hm hn L lim true) (clock C M N L lim B true)
      (fun z => z = G Mc q (lv [] st)) (fun _ => prog) := by rintro _ rfl; exact he
  have h := fwdRuns_of_sruns O _ _ sr _ rfl
  simpa only [routine,layout_G,prog,continueLaw,finishLaw,finalView,LocalRoutine.run_store_init,
    ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,
    PMF.bind_map,PMF.map_comp,Function.comp_apply,Function.comp_def,Prod.map_fst,Prod.map_snd,Prod.map,id,
    draw,PKE.HybridRelay.drawLocal,Machine.run,w] using h

/-- One simulated query and its one external oracle call, including the new private state. -/
theorem runs_step {ops : ℕ} {S : Type} (O : Fin ops × List Bool → StateT S PMF (List Bool))
    (op : Fin ops) (Mc M N : Machine) (hm : M.tapes ≤ Mc.tapes) (hn : N.tapes ≤ Mc.tapes)
    (L lim B : ℕ) (q st : List Bool) (hL : L+1 ≤ nn C) (hs : st.length ≤ nn C)
    (hspace : 4*nn C+4 ≤ B) (hM : M.time ≤ B) (hN : N.time ≤ B)
    (hI : (input false st (q.take (L+1))).length ≤ B)
    (good : ∀ p ∈ (M.run (input false st (q.take (L+1)))).support, Good C p)
    (μ : List Bool → List Bool → PMF (List Bool × List Bool))
    (hμ : ∀ p a, N.run (MultiTapeTM.frame (a.take (CommitQuery.limit C lim)) ++ cont p) =
      (μ p a).map fun r => encodeTuple [r.1,r.2])
    (hf : ∀ p a r, r ∈ (μ p a).support → r.1.length < nn C ∧ r.2.length < nn C) :
    Relay.FwdRuns O (routine C op Mc M N hm hn L lim B false) (Inline.layout q [] st)
      (fun u => (M.run (input false st (q.take (L+1)))).bind fun p =>
        (O (op,req p) u).bind fun (a,u') =>
          (μ p a).map fun r => (Inline.layout q r.1 r.2,u')) := by
  let I := input false st (q.take (L+1))
  let P := ProbOracleComp.sample (draw M I) >>= fun p => continueLaw C op Mc N false q p lim
  have sr : SRuns (engine C op Mc M N hm hn L lim false) (clock C M N L lim B false)
      (fun z => z = G Mc q (lv [] st)) (fun _ => P) := by
    rintro _ rfl; exact at_engine C op Mc M N hm hn L lim B false q st hL hs hspace hI hM hN good
  have fin (p a : List Bool) (u : S) :
      let J := MultiTapeTM.frame (a.take (CommitQuery.limit C lim)) ++ cont p
      ProbOracleComp.runWith O (finishLaw C Mc N false q J) u =
        (μ p a).map fun r => (G Mc q (lv r.1 r.2),u) := by
    intro J
    simp only [finishLaw,ProbOracleComp.runWith_map,ProbOracleComp.runWith_sample,PMF.map_comp]
    change (N.run J).map _ = _
    rw [hμ,PMF.map_comp,← PMF.bind_pure_comp,← PMF.bind_pure_comp]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro r hr
    simp only [Function.comp_apply,finalView,Prod.map,id,LocalRoutine.run_store_step C J r.1 r.2 (hf p a r hr).1 (hf p a r hr).2]
  simpa only [routine,layout_G,P,continueLaw,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_query,PMF.bind_map,Function.comp_def,fin,I,draw,PKE.HybridRelay.drawLocal,Machine.run]
    using fwdRuns_of_sruns O _ _ sr _ rfl

end Foundations.CSM.ExchangeRoutine
