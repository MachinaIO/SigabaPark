import Definitions.Def_Foundations_CramerShoup_RedQueryPhase
import Definitions.Def_Foundations_CramerShoup_RedInline

/-! # Bounded input and output handling for private oracle routines

An initializer receives the raw query prefix and installs its output on the
private tape. A state transition receives two framed words, the private state
and the query prefix, and returns two framed words, the answer and new state.
Both cases leave the original query intact.
-/
namespace Foundations.CSM.LocalRoutine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR ElGamalM
open QueryPhase
variable (C : CramerShoup.Comp)

def load (init : Bool) : Move (nn C) :=
  if init then (Move.clear 2).seq ((Move.copy 40 39).seq (Move.clear 39))
  else (Move.write 40 2 (by decide)).seq (Move.write 40 39 (by decide))

def store (init : Bool) : Move (nn C) :=
  (Move.clear 40).seq <| if init then (Move.copy 2 41).seq (Move.clear 41)
  else (Move.copy 40 41).seq <| (Move.clear 41).seq <|
    (Move.read 1 40 (by decide) (by decide) (by decide)).seq <|
    Move.read 2 40 (by decide) (by decide) (by decide)

def input (init : Bool) (st x : List Bool) := if init then x else encodeTuple [st,x]
def buffered (x : List Bool) : Store 42 := Function.update (lv [] []) 40 x

theorem run_load (init : Bool) (st x : List Bool) (hs : st.length ≤ nn C) (hx : x.length ≤ nn C) :
    Prog.run (load C init).block.prog (Function.update (lv [] st) 39 x) =
      buffered (input init st x) := by
  rw [(load C init).law]
  · funext j
    cases init <;> by_cases h2 : j = 2 <;> by_cases h39 : j = 39 <;> by_cases h40 : j = 40 <;>
      simp_all [load,input,buffered,Move.seq,Move.write,Move.copy,Move.clear,Function.update_apply,
        lv,encodeTuple_cons,encodeTuple_nil]
  · cases init <;> simp [load,Move.seq,Move.clear,Move.copy,Move.write,lv,hs,hx]

theorem run_store_init (I w : List Bool) :
    Prog.run (store C true).block.prog (Function.update (buffered I) 41 w) = lv [] w := by
  rw [(store C true).law]
  · funext j
    by_cases h2 : j = 2 <;> by_cases h40 : j = 40 <;> by_cases h41 : j = 41 <;>
      simp_all [store,buffered,Move.seq,Move.copy,Move.clear,Function.update_apply,lv]
  · simp [store,Move.seq,Move.copy,Move.clear]

theorem run_store_step (I a st : List Bool) (ha : a.length < nn C) (hs : st.length < nn C) :
    Prog.run (store C false).block.prog (Function.update (buffered I) 41 (encodeTuple [a,st])) = lv a st := by
  rw [(store C false).law]
  · funext j
    by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;> by_cases h40 : j = 40 <;> by_cases h41 : j = 41 <;>
      simp_all [store,buffered,Move.seq,Move.copy,Move.clear,Move.read,Function.update_apply,lv,
        encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single]
  · simp [store,buffered,Move.seq,Move.copy,Move.clear,Move.read,lv,ha,hs,encodeTuple_cons,encodeTuple_nil,
      peel_frame,peel_single]

noncomputable def engine (ops : ℕ) (Mc M : Machine) (h : M.tapes ≤ Mc.tapes) (L : ℕ) (init : Bool) :=
  (takePhase (Op := Fin ops) L (eT Mc)).seq ((view ops Mc (load C init).block.prog).seq
    ((work ops Mc M h).seq (view ops Mc (store C init).block.prog)))

def clock (M : Machine) (L B : ℕ) (init : Bool) :=
  takeTime L + (timeBoundT (load C init).block.prog (fun _ => B) +
    (machTime M + timeBoundT (store C init).block.prog (fun _ => B)))

noncomputable def routine (ops : ℕ) (Mc M : Machine) (h : M.tapes ≤ Mc.tapes) (L B : ℕ) (init : Bool) :=
  fwdF (engine C ops Mc M h L init) (clock C M L B init)

private theorem at_body (ops : ℕ) (Mc M : Machine) (ht : M.tapes ≤ Mc.tapes) (L B : ℕ)
    (init : Bool) (q st : List Bool) (hL : L+1 ≤ nn C) (hs : st.length ≤ nn C)
    (hB : nn C ≤ B) (hI : (input init st (q.take (L+1))).length ≤ B) (hm : M.time ≤ B) :
    let I := input init st (q.take (L+1))
    At (engine C ops Mc M ht L init) (clock C M L B init) (G Mc q (lv [] st))
      (ProbOracleComp.sample (PKE.HybridRelay.drawLocal M I) >>= fun w =>
        pure (G Mc q (Prog.run (store C init).block.prog (Function.update (buffered I) 41 w)))) := by
  intro I
  let x := q.take (L+1)
  have hx : x.length ≤ nn C := (List.length_take_le ..).trans hL
  apply thenPure (at_take ops Mc L q st)
  have pre := at_view ops Mc (load C init).block.prog (load C init).block.loops (load C init).block.coins B q
    (Function.update (lv [] st) 39 x) (fits_upd (fits_lv (by simp) (hs.trans hB)) _ (hx.trans hB))
  rw [run_load C init st x hs hx] at pre
  apply thenPure pre
  let v := buffered I
  let post := (store C init).block.prog
  have hi : v 40 = I := by simp [v,buffered]
  have hw := at_work ops Mc M ht q v (by simp [v,buffered,lv])
  rw [hi] at hw
  let g := fun z : Store (nT Mc) => (pure (G Mc q (Prog.run post (fun i => z (eW Mc i)))) : Call (ops := ops))
  have tail := thenSample (PKE.HybridRelay.drawLocal M I) (fun r => G Mc q (Function.update v 41 r)) g hw (by
    intro r hr
    have hrs : r ∈ (M.run I).support := hr
    have hlen := length_le_time_of_mem M I r hrs
    have fit := fits_upd (fits_upd (fits_lv (a := []) (w := []) (B := B) (by simp) (by simp)) 40 hI) 41 (hlen.trans hm)
    simpa only [g,G_comp] using at_view ops Mc post (store C init).block.loops (store C init).block.coins B q
      (Function.update v 41 r) fit)
  simpa only [g,G_comp] using tail

theorem runs_init {ops : ℕ} {τ : Type} (O : Fin ops × List Bool → StateT τ PMF (List Bool))
    (Mc M : Machine) (ht : M.tapes ≤ Mc.tapes) (L B : ℕ) (q st : List Bool) (hL : L+1 ≤ nn C)
    (hs : st.length ≤ nn C) (hB : nn C ≤ B) (hm : M.time ≤ B) :
    Relay.FwdRuns O (routine C ops Mc M ht L B true) (Inline.layout q [] st)
      (fun u => (M.run (q.take (L+1))).map fun w => (Inline.layout q [] w,u)) := by
  let d := PKE.HybridRelay.drawLocal M (q.take (L+1))
  have a := at_body C ops Mc M ht L B true q st hL hs hB ((List.length_take_le ..).trans (hL.trans hB)) hm
  simp only [input,ite_true,run_store_init] at a
  have sr : SRuns (engine C ops Mc M ht L true) (clock C M L B true) (fun s => s = G Mc q (lv [] st))
      (fun _ => ProbOracleComp.sample d >>= fun w => pure (G Mc q (lv [] w))) := by rintro _ rfl; exact a
  have h := fwdRuns_of_sruns O _ _ sr _ rfl
  simpa only [routine,layout_G,PMF.bind_bind,PMF.pure_bind,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.bind_map,
    Function.comp_apply,ProbOracleComp.runWith_pure,← PMF.bind_pure_comp,Function.comp_def,d,Machine.run,PKE.HybridRelay.drawLocal] using h

theorem runs_step {ops : ℕ} {τ : Type} (O : Fin ops × List Bool → StateT τ PMF (List Bool))
    (Mc M : Machine) (ht : M.tapes ≤ Mc.tapes) (L B : ℕ) (q st : List Bool) (hL : L+1 ≤ nn C)
    (hs : st.length ≤ nn C) (hB : nn C ≤ B) (hm : M.time ≤ B)
    (hI : (input false st (q.take (L+1))).length ≤ B) (μ : PMF (List Bool × List Bool))
    (hM : M.run (input false st (q.take (L+1))) = μ.map (fun r => encodeTuple [r.1,r.2]))
    (hf : ∀ r ∈ μ.support, r.1.length < nn C ∧ r.2.length < nn C) :
    Relay.FwdRuns O (routine C ops Mc M ht L B false) (Inline.layout q [] st)
      (fun u => μ.map fun r => (Inline.layout q r.1 r.2,u)) := by
  let I := input false st (q.take (L+1))
  let d := PKE.HybridRelay.drawLocal M I
  let emit := fun w => G Mc q (Prog.run (store C false).block.prog (Function.update (buffered I) 41 w))
  have a := at_body C ops Mc M ht L B false q st hL hs hB hI hm
  have sr : SRuns (engine C ops Mc M ht L false) (clock C M L B false) (fun s => s = G Mc q (lv [] st))
      (fun _ => ProbOracleComp.sample d >>= fun w => pure (emit w)) := by rintro _ rfl; exact a
  have h := fwdRuns_of_sruns O _ _ sr _ rfl
  have he (u : τ) : ProbOracleComp.runWith O (ProbOracleComp.sample d >>= fun w => pure (emit w)) u =
      μ.map (fun r => (G Mc q (lv r.1 r.2),u)) := by
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.bind_map,Function.comp_apply,
      ProbOracleComp.runWith_pure]
    change (M.run I).bind _ = _
    rw [hM,PMF.bind_map,← PMF.bind_pure_comp]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro r hr
    simp [Function.comp_def,emit,run_store_step C I r.1 r.2 (hf r hr).1 (hf r hr).2]
  simpa only [routine,layout_G,he] using h

theorem counts (init : Bool) :
    pcount (load C init).block.prog ≤ 64*(nn C+1) ∧ pcount (store C init).block.prog ≤ 64*(nn C+1) := by
  have h (r : Move (nn C)) (hr : r.block.weight ≤ 64) : pcount r.block.prog ≤ 64*(nn C+1) :=
    r.block.count.trans (Nat.mul_le_mul_right _ hr)
  constructor <;> apply h <;> cases init <;> simp only [load,store,Bool.false_eq_true,ite_false,ite_true,Move.seq,Move.write,Move.copy,Move.clear,Move.read,Route.seq,Route.write,Route.copy,Route.clear,Route.read] <;> decide

theorem clock_bound (M : Machine) (L B : ℕ) (init : Bool) :
    let n := 64*(nn C+1)
    clock C M L B init ≤ takeTime L + 2*(n*(2*(B+n)+5)) + 30*M.cost^2 := by
  intro n
  have pc := counts C init
  have aux (P : Prog 42) (hl : P.LoopFree) (hc : pcount P ≤ n) :
      timeBoundT P (fun _ => B) ≤ n*(2*(B+n)+5) :=
    (timeBoundT_le_pcount P hl _ (fun _ => le_rfl)).trans (Nat.mul_le_mul hc (by omega))
  have hp := aux _ (load C init).block.loops pc.1
  have hq := aux _ (store C init).block.loops pc.2
  have hm := EtMR.machTime_le M
  unfold clock
  omega

theorem states_bound (ops : ℕ) (Mc M : Machine) (ht : M.tapes ≤ Mc.tapes) (L B : ℕ) (init : Bool) :
    Fintype.card (routine C ops Mc M ht L B init).State ≤
      2*L+10+120*(64*(nn C+1))+machStates M := by
  unfold routine engine
  rw [states_fwdF,Nat.card_sum,natCard_takePhase,Nat.card_sum,natCard_prog,Nat.card_sum,natCard_machPhase,natCard_prog]
  have pc := counts C init
  have hp := ElGamalE.size_le_pcount _ (load C init).block.loops
  have hq := ElGamalE.size_le_pcount _ (store C init).block.loops
  omega

end Foundations.CSM.LocalRoutine
