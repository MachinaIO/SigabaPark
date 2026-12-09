import Definitions.Def_Foundations_CramerShoup_RedWitnessRead

/-! # Packing the private state with a cached view, replay and witness -/
namespace Foundations.CSM.Packed
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine SchnorrM EtMR ElGamalM
set_option maxRecDepth 8192
variable (C : CramerShoup.Comp)

def state (w view replay seed : List Bool) := encodeTuple [w,view,replay] ++ seed

noncomputable def wide (m : Move (nn C)) : Machine :=
  machB 0 (.nop 3) (.nop 3) m.block.prog (4*nn C+4)

theorem wide_run (m : Move (nn C)) (x : List Bool) (hx : x.length ≤ 4*nn C+4) (hr : m.ready (inputStore 0 x)) :
    (wide C m).run x = PMF.pure (m.act (inputStore 0 x) 1) := by
  rw [wide,run_machBX_zero m.block.shape,run_nop,run_nop,List.take_of_length_le (by omega)]
  have h : Function.update (inputStore (0 : Fin 42) x) 2 [] = inputStore 0 x := by
    funext j; by_cases hj : j = 2 <;> simp [hj,inputStore,Function.update_apply]
  rw [h,m.law _ hr]

theorem wide_cost (m : Move (nn C)) (t : ℕ) (hw : m.block.weight ≤ 250) :
    (wide C m).cost ≤ KMX * X C t^4 := by
  have hn := nn_le C t
  have hx := one_le_X C t
  have h := Nat.mul_le_mul_right (nn C+1) hw
  exact machCostX m.block.shape (by decide) _ _ hx (by omega) (by omega) (by omega)

def pack (nested : Bool) : Move (nn C) :=
  (Move.copy 30 0).seq <|
  (if nested then (Move.read 31 30 (by decide) (by decide) (by decide)).seq (Move.copy 30 31)
    else Move.clear 31).seq <|
  (Move.read 3 30 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 30 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 5 (pwE C)).seq <| (Move.write 6 5 (by decide)).seq <| (Move.write 6 4 (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq <| (Move.write 1 6 (by decide)).seq <| (Move.write 1 5 (by decide)).seq <|
  Move.takeWord 1 0 (by decide) (nn C) le_rfl

def raw (nested : Bool) (key pk tail extra : List Bool) :=
  let body := MultiTapeTM.frame key ++ MultiTapeTM.frame pk ++ tail
  if nested then MultiTapeTM.frame body ++ extra else body

theorem run_pack (nested : Bool) (key pk tail extra : List Bool)
    (hk : key.length < nn C) (hp : pk.length < nn C)
    (hb : (MultiTapeTM.frame key ++ MultiTapeTM.frame pk ++ tail).length < nn C)
    (hv : (PKE.view C.p pk).length ≤ nn C) (hi : (raw nested key pk tail extra).length ≤ nn C) :
    (wide C (pack C nested)).run (raw nested key pk tail extra) =
      PMF.pure (state [] (PKE.view C.p pk) [] (raw nested key pk tail extra)) := by
  have he : (pwE C).length ≤ nn C := by unfold nn Nb Sz; omega
  have he' : (PKE.paramsWord C.p).length ≤ nn C := he
  have act (u : List Bool) (hu : u.length ≤ nn C) := List.take_of_length_le hu
  cases nested <;> simp only [raw,Bool.false_eq_true,ite_false,ite_true] at hi ⊢
  all_goals
    simp only [List.append_assoc] at hi ⊢
    have vb := hv
    simp [PKE.view,encodeTuple_cons,encodeTuple_nil] at vb
    simp only [List.length_append,length_frame] at hb
    rw [wide_run _ _ _ (by omega)]
    all_goals
      simp (config := {maxSteps := 600000}) [pack,raw,state,PKE.view,pwE,Move.seq,Move.copy,Move.clear,Move.read,
        Move.literal,Move.write,Move.takeWord,encodeTuple_cons,encodeTuple_nil,List.append_assoc,peel_frame,
        inputStore,act _ hi,act _ he',he',hk,hp,hb,List.append_assoc] <;>
        omega

theorem bounded_pack (b : Bool) : Bounded (fun C _ => wide C (pack C b)) := by
  refine ⟨KMX,4,fun C t => wide_cost C _ t ?_⟩
  cases b <;> simp only [pack,Move.seq,Move.copy,Move.clear,Move.read,Move.literal,Move.write,Move.takeWord,
    Route.seq,Route.copy,Route.clear,Route.read,Route.literal,Route.write,Bool.false_eq_true,ite_true,ite_false] <;> decide

def getView : Move (nn C) :=
  (Move.copy 30 2).seq <| (Move.read 3 30 (by decide) (by decide) (by decide)).seq <|
  (Move.read 1 30 (by decide) (by decide) (by decide)).seq <| (Move.clear 3).seq (Move.clear 30)

theorem view_read (w v r seed : List Bool) (hw : w.length < nn C) (hv : v.length < nn C) :
    run (getView C).block.prog (lv [] (state w v r seed)) = lv v (state w v r seed) := by
  rw [(getView C).law]
  · funext j
    by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;> by_cases h3 : j = 3 <;> by_cases h30 : j = 30 <;>
      simp_all [getView,Move.seq,Move.copy,Move.read,Move.clear,Function.update_apply,lv,state,
        encodeTuple_cons,encodeTuple_nil,List.append_assoc,peel_frame]
  · simp [getView,Move.seq,Move.copy,Move.read,Move.clear,lv,state,encodeTuple_cons,encodeTuple_nil,
      List.append_assoc,peel_frame,hw,hv]

noncomputable def viewRoutine (ops : ℕ) (Mc : Machine) (B : ℕ) :=
  fwdF (QueryPhase.view ops Mc (getView C).block.prog) (timeBoundT (getView C).block.prog (fun _ => B))

theorem runs_view {ops : ℕ} {S : Type} (O : Fin ops × List Bool → StateT S PMF (List Bool))
    (Mc : Machine) (B : ℕ) (q w v r seed : List Bool) (hw : w.length < nn C) (hv : v.length < nn C)
    (hB : (state w v r seed).length ≤ B) :
    Relay.FwdRuns O (viewRoutine C ops Mc B) (Inline.layout q [] (state w v r seed))
      (fun u => PMF.pure (Inline.layout q v (state w v r seed),u)) := by
  let st := state w v r seed
  have h := QueryPhase.at_view ops Mc _ (getView C).block.loops (getView C).block.coins B q (lv [] st)
    (fits_lv (by simp) hB)
  rw [view_read C w v r seed hw hv] at h
  have sr : SRuns (QueryPhase.view ops Mc (getView C).block.prog) (timeBoundT (getView C).block.prog (fun _ => B))
      (fun s => s = G Mc q (lv [] st)) (fun _ => pure (G Mc q (lv v st))) := by rintro _ rfl; exact h
  simpa only [viewRoutine,layout_G,ProbOracleComp.runWith_pure,st] using fwdRuns_of_sruns O _ _ sr _ rfl

end Foundations.CSM.Packed
