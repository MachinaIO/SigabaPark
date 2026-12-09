import Definitions.Def_Foundations_CramerShoup_Scan
import Definitions.Def_Foundations_CramerShoup_Select

/-! # Drawing the independent secret state of a reduction

The reduction retains its external challenge while drawing the keyed-hash key
and the six independent exponents. On DDH input the resulting tape consists
of the framed secret state followed by the three original group elements.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog

set_option maxRecDepth 8192
variable (C : CramerShoup.Comp)

def packRest : Move (Nb C) :=
  (Move.takeWord 3 0 (by decide) C.pH.keyLen (by unfold Nb Sz; omega)).seq <|
  (Move.write 1 3 (by decide)).seq <|
  Move.takeWord 1 0 (by decide) (6*expFrameLen C) (by
    unfold expFrameLen Nb Sz W DHM.DHImpl.W; omega)

theorem run_packRest (r : CramerShoup.Rest) (hs : r.s.length = C.pH.keyLen) :
    ((packRest C).machine C).run (r.s ++ secretFields C r) = PMF.pure (st C r) := by
  have hh := length_secretFields C r
  have htake : (r.s ++ secretFields C r).take C.pH.keyLen = r.s := by rw [← hs]; simp
  have hdrop : (r.s ++ secretFields C r).drop C.pH.keyLen = secretFields C r := by rw [← hs]; simp
  have form : st C r = MultiTapeTM.frame r.s ++ secretFields C r := rfl
  rw [form,Move.run_machine]
  · simp [packRest,Move.seq,Move.takeWord,Move.write,inputStore,htake,hdrop,
      List.take_of_length_le hh.le]
  · rw [List.length_append,hs,hh]; unfold nn Nb expFrameLen Sz W DHM.DHImpl.W; omega
  · simp [packRest,Move.seq,Move.takeWord,Move.write,inputStore,htake,hdrop,hs,Nb,Sz]; omega

theorem keyTapeLaw_six (t : ℕ) :
    keyTapeLaw C t 6 = (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).map
      (fun r => r.s ++ secretFields C r) := by
  simp only [keyTapeLaw,CramerShoup.restLaw,PMF.map_bind,PMF.pure_map,PMF.bind_bind,PMF.bind_map,
    secretFields,Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.append_nil,List.append_assoc,
    ← PMF.bind_pure_comp,Function.comp_def,PMF.pure_bind]

noncomputable def restDraw (t : ℕ) := (keyDraws C t 6).andThenLin ((packRest C).machine C)

theorem run_restDraw (hv : C.P.Valid) (t : ℕ) (x : List Bool) :
    (restDraw C t).run x = (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).map (st C) := by
  rw [restDraw,Machine.run_andThenLin,run_keyDraws C hv t 6 (by decide),keyTapeLaw_six,PMF.bind_map,
    ← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  exact run_packRest C r (rest_bounds C hv t hr).1

theorem bounded_restDraw : Bounded restDraw := by
  apply Bounded.seq (F := fun C t => keyDraws C t 6)
  · exact ⟨(500000*KMX)^6*KMX,28,fun C t => cost_keyDraws C t 6⟩
  · apply bounded_route packRest
    intro C; change 2+(5+2) ≤ 1000; decide

def reserve : Route (Nb C) := (Route.literal 1 [false]).seq (saveTail C)

noncomputable def reductionDraw (t : ℕ) :=
  ((reserve C).machine C).andThenLin (Carry.onFirst (restDraw C t) (nn C))

theorem run_reductionDraw (hv : C.P.Valid) (t : ℕ) (x : List Bool) (hx : 1+x.length ≤ nn C) :
    (reductionDraw C t).run x = (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).map
      (fun r => MultiTapeTM.frame (st C r) ++ x) := by
  have hx' : x.length ≤ nn C := by omega
  have pre : ((reserve C).machine C).run x = PMF.pure (MultiTapeTM.frame [] ++ x) := by
    rw [Route.run_machine_le C _ hx',reserve,Route.seq,run_seq,Route.run_literal _ _ _ (by
      change 1 ≤ Nb C; unfold Nb Sz; omega) (by simp [inputStore]),saveTail,
      NumberKit.run_moveN (by decide)]
    simp [inputStore,List.take_of_length_le hx',MultiTapeTM.frame]
  rw [reductionDraw,Machine.run_andThenLin,pre,PMF.pure_bind,Carry.run_onFirst _ _ [] x (by
    simp [MultiTapeTM.frame]; omega),run_restDraw C hv,PMF.map_comp]
  rfl

theorem run_ddhDraw (hv : C.P.Valid) (t α β γ : ℕ) :
    (reductionDraw C t).run (C.P.elt α ++ C.P.elt β ++ C.P.elt γ) =
      (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).map
        (fun r => MultiTapeTM.frame (st C r) ++ (C.P.elt α ++ C.P.elt β ++ C.P.elt γ)) := by
  apply run_reductionDraw C hv
  simp [length_elt,nn,Nb]; have := width_le_Sz C; omega

theorem bounded_reductionDraw : Bounded reductionDraw := by
  apply Bounded.seq (F := fun C _ => (reserve C).machine C)
  · exact ⟨KMX,4,fun C t => Route.cost C t _ (by change 1+128 ≤ 1000; decide)⟩
  · obtain ⟨k,d,h⟩ := bounded_restDraw
    refine ⟨16052472*k,d+1,fun C t => ?_⟩
    have hn := nn_le C t
    have h1 := one_le_X C t
    have hf : Carry.onFirstFactor (nn C) ≤ 16052472 * X C t := by unfold Carry.onFirstFactor; omega
    calc
      _ ≤ _ := Carry.cost_onFirst_le _ _
      _ ≤ (16052472*X C t)*(k*X C t^d) := Nat.mul_le_mul hf (h C t)
      _ = _ := by rw [pow_succ]; ring

end Foundations.CSM
