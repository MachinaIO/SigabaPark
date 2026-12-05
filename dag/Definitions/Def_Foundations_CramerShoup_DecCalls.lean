import Definitions.Def_Foundations_CramerShoup_DecOutput
import Definitions.Def_Foundations_CramerShoup_Encrypt

/-! # KDF and symmetric decryption continuations -/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
variable (C : CramerShoup.Comp)

noncomputable def answerCall := Carry.onFirst ((C.e.machine AE.Alg.dec).andThenLin (answerM C)) (nn C)
noncomputable def decDem := ((decCipher C).machine C).andThenLin
  ((answerCall C).andThenLin ((decFinish C).machine C))
noncomputable def decKey := (normCall C (C.h.machine KDF.Alg.eval)).andThenLin (decDem C)

theorem deterministic_normCall (M : Machine) (h : M.Deterministic) : (normCall C M).Deterministic :=
  Carry.deterministic_onFirst _ (Carry.deterministic_andThenLin _ _ h (Route.deterministic C _)) _

theorem deterministic_decKey : (decKey C).Deterministic :=
  Carry.deterministic_andThenLin _ _ (deterministic_normCall C _ (C.h.deterministic _ rfl))
    (Carry.deterministic_andThenLin _ _ (Route.deterministic C _) (Carry.deterministic_andThenLin _ _
      (Carry.deterministic_onFirst _ (Carry.deterministic_andThenLin _ _ (C.e.deterministic _ rfl)
        (deterministic_answer C)) _) (Route.deterministic C _)))

theorem bounded_answerCall : Bounded (fun C _ => answerCall C) := by
  obtain ⟨a,b,h⟩ := bounded_answer
  refine ⟨16052472*500000*a,b+2,fun C t => ?_⟩
  have hn := nn_le C t
  have h1 := one_le_X C t
  have hf : Carry.onFirstFactor (nn C) ≤ 16052472 * X C t := by unfold Carry.onFirstFactor; omega
  calc
    _ ≤ _ := Carry.cost_onFirst_le _ _
    _ ≤ (16052472*X C t)*(500000*X C t*(a*X C t^b)) := Nat.mul_le_mul hf
      ((Machine.cost_andThenLin_le_mul _ _).trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (component_costs C t).2.2.2) (h C t)))
    _ = _ := by rw [pow_add]; ring

theorem bounded_decKey : Bounded (fun C _ => decKey C) :=
  (bounded_normCall _ (fun C t => (component_costs C t).2.1)).seq
    ((bounded_route decCipher decCipher_weight).seq (bounded_answerCall.seq (bounded_route decFinish decFinish_weight)))

theorem run_decDem (k c : List Bool) (bit : Bool) (hk : k.length ≤ Sz C) (hc : c.length ≤ Sz C) :
    (decDem C).run (encodeTuple [k,c,[bit]]) =
      ((AE.dec C.pC C.e k c).map fun p => encodeTuple [if bit then AE.decAnswerIn C.pC p else [false]]) := by
  have h1 : 1 ≤ Sz C := by unfold Sz; omega
  have hd : Td C + 1 ≤ Sz C := by unfold Sz; omega
  have hp : (pwC C).length ≤ Sz C := by unfold Sz; omega
  have hx : (encodeTuple [encodeTuple [pwC C,k,c],[bit]]).length ≤ nn C := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,nn,Nb]; omega
  let arg := encodeTuple [pwC C,k,c]
  rw [decDem,pureStage (run_decCipher C k c [bit] hk hc (by simpa)),Machine.run_andThenLin,answerCall,
    Prog.encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simpa only [Prog.encodeTuple_cons] using hx),
    Machine.run_andThenLin,PMF.bind_map,PMF.bind_bind]
  simp only [AE.dec,out2,Impl.run,PMF.map_comp]
  rw [← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro w hw
  have hl : w.length ≤ Td C := ElGamalM.length_le_time_of_mem _ _ _ hw
  have hN : w.length ≤ Nb C := by unfold Nb; omega
  rw [run_answerM C w hN,PMF.pure_bind]
  have hm := (scan_length (Nb C) (scan (Nb C) w).2).1.trans (scan_length (Nb C) w).2
  have ha : (AE.decAnswerIn C.pC (dec2 w)).length ≤ Sz C := by
    rw [answer_value C w hN]
    split <;> simp [answerMsg] <;> omega
  rw [show (AE.sig AE.Alg.dec).outputs.length = 2 by rfl]
  have finish := run_decFinish C _ [bit] ha (by simpa)
  cases bit <;> simpa [Prog.encodeTuple_cons,Function.comp_def,dec2,hd] using finish

theorem run_decKey (v z c : List Bool) (bit : Bool) (hv : v.length ≤ Sz C)
    (hz : z.length ≤ Sz C) (hc : c.length ≤ Sz C) :
    (decKey C).run (encodeTuple [encodeTuple [pwK C,v,z],c,[bit]]) =
      if bit then ((KDF.eval C.pK C.h v z).bind fun k =>
        (AE.dec C.pC C.e k c).map (AE.decAnswerIn C.pC)).map (fun a => encodeTuple [a])
      else PMF.pure (encodeTuple [[false]]) := by
  have hp : (pwK C).length ≤ Sz C := by unfold Sz; omega
  have h1 : 1 ≤ Sz C := by unfold Sz; omega
  have hx : (encodeTuple [encodeTuple [pwK C,v,z],c,[bit]]).length ≤ nn C := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,nn,Nb]; omega
  rw [decKey,Machine.run_andThenLin,run_normCall C _ _ _ hx (by change Tk C ≤ Nb C; unfold Nb Sz; omega),
    kdf_raw,PMF.bind_map]
  have h (k) (hk : k ∈ (KDF.eval C.pK C.h v z).support) : k.length ≤ Sz C := by
    rw [← kdf_raw] at hk
    exact (decoded_length _ _ _ hk).trans (show Tk C ≤ Sz C by unfold Sz; omega)
  cases bit with
  | true =>
    simp only [ite_true,PMF.map_bind,PMF.map_comp]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro k hk
    simpa only [Function.comp_def,ite_true] using run_decDem C k c true (h k hk) hc
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    conv_rhs => rw [← PMF.bind_const (KDF.eval C.pK C.h v z) (PMF.pure (encodeTuple [[false]]))]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro k hk
    rw [Function.comp_apply,run_decDem C k c false (h k hk) hc]
    exact PMF.map_const _ _

end Foundations.CSM
