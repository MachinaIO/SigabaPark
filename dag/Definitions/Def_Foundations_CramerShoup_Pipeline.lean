import Definitions.Def_Foundations_CramerShoup_RouteSemantics
import Definitions.Def_Foundations_CramerShoup_Calls
import Definitions.Def_Foundations_CramerShoup_GroupPower
import Definitions.Def_Foundations_CramerShoup_KeyGen

/-!
# Composition rules for the Cramer–Shoup encryption and decryption machines

A normalized call executes a component, decodes its single output, and
replaces the first frame while retaining the saved fields. Polynomial cost
certificates quantify their constants before the component bundle and coin budget.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open ElGamalM

def Bounded (F : CramerShoup.Comp → ℕ → Machine) : Prop :=
  ∃ k d : ℕ, ∀ C t, (F C t).cost ≤ k * X C t ^ d

theorem Bounded.seq {F G : CramerShoup.Comp → ℕ → Machine} (f : Bounded F) (g : Bounded G) :
    Bounded (fun C t => (F C t).andThenLin (G C t)) := by
  obtain ⟨a,b,hf⟩ := f
  obtain ⟨c,d,hg⟩ := g
  refine ⟨500000*a*c,b+d,fun C t => ?_⟩
  calc
    _ ≤ 500000 * (F C t).cost * (G C t).cost := Machine.cost_andThenLin_le_mul _ _
    _ ≤ 500000 * (a*X C t^b) * (c*X C t^d) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (hf C t)) (hg C t)
    _ = _ := by rw [pow_add]; ring

theorem bounded_route (r : (C : CramerShoup.Comp) → Move (Nb C)) (h : ∀ C, (r C).block.weight ≤ 1000) :
    Bounded (fun C _ => (r C).machine C) := ⟨KMX,4,fun C t => Route.cost C t _ (h C)⟩

theorem bounded_group : Bounded (fun C _ => groupM C) := ⟨KMX,4, cost_groupM⟩
theorem bounded_draw : Bounded drawM := ⟨KMX,4,cost_drawM⟩

noncomputable def normCall (C : CramerShoup.Comp) (M : Machine) : Machine :=
  Carry.onFirst (M.andThenLin (unboxM C)) (nn C)

theorem run_normCall (C : CramerShoup.Comp) (M : Machine) (arg : List Bool) (save : List (List Bool))
    (hx : (encodeTuple (arg :: save)).length ≤ nn C) (ht : M.time ≤ Nb C) :
    (normCall C M).run (encodeTuple (arg::save)) =
      ((M.run arg).map StreamCipher.dec1).map (fun w => encodeTuple (w::save)) := by
  rw [normCall, Prog.encodeTuple_cons, Carry.run_onFirst _ _ _ _ (by simpa only [Prog.encodeTuple_cons] using hx),
    Machine.run_andThenLin, PMF.map_bind, ← PMF.bind_pure_comp (f := StreamCipher.dec1), PMF.map_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro w hw
  rw [run_unboxM C w ((length_le_time_of_mem _ _ _ hw).trans ht)]
  simp [Function.comp_def, Prog.encodeTuple_cons]

theorem bounded_normCall (M : CramerShoup.Comp → Machine) (hm : ∀ C t, (M C).cost ≤ X C t) :
    Bounded (fun C _ => normCall C (M C)) := by
  refine ⟨16052472*500000*KMX,6,fun C t => ?_⟩
  have hn := nn_le C t
  have h1 := one_le_X C t
  have hf : Carry.onFirstFactor (nn C) ≤ 16052472 * X C t := by unfold Carry.onFirstFactor; omega
  calc
    _ ≤ Carry.onFirstFactor (nn C) * ((M C).andThenLin (unboxM C)).cost := Carry.cost_onFirst_le _ _
    _ ≤ (16052472*X C t) * (500000*(X C t)*(KMX*X C t^4)) :=
      Nat.mul_le_mul hf ((Machine.cost_andThenLin_le_mul _ _).trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hm C t)) (cost_unboxM C t)))
    _ = _ := by ring

theorem run_groupTuple (C : CramerShoup.Comp) (hv : C.P.Valid) (s b : ℕ) (e : List Bool)
    (save : List (List Bool)) (he : e.length < Nb C)
    (hx : (encodeTuple (C.P.elt s :: C.P.elt b :: e :: save)).length ≤ nn C) :
    (groupM C).run (encodeTuple (C.P.elt s :: C.P.elt b :: e :: save)) =
      PMF.pure (encodeTuple (C.P.elt (s+b*val e) :: save)) := by
  simpa only [powInput, Prog.encodeTuple_cons, elt_mod_q hv] using
    run_groupM_elt C hv s b e (encodeTuple save) he hx

theorem hash_raw (C : CramerShoup.Comp) (s v w : List Bool) :
    ((C.hH.machine TCRHash.Alg.hash).run (encodeTuple [pwH C,s,encodeTuple [v,w]])).map StreamCipher.dec1 =
      PMF.pure (CramerShoup.dig C s (encodeTuple [v,w])) := by
  have h := CramerShoup.hash_eq_dig C s (encodeTuple [v,w])
  simp only [TCRHash.hash, out1, Impl.run, PMF.map_comp] at h
  exact h

theorem kdf_raw (C : CramerShoup.Comp) (v z : List Bool) :
    ((C.h.machine KDF.Alg.eval).run (encodeTuple [pwK C,v,z])).map StreamCipher.dec1 = KDF.eval C.pK C.h v z := by
  simp only [KDF.eval, out1, Impl.run, PMF.map_comp]; rfl

theorem cipher_raw (C : CramerShoup.Comp) (k m : List Bool) :
    ((C.e.machine AE.Alg.enc).run (encodeTuple [pwC C,k,m])).map StreamCipher.dec1 = AE.enc C.pC C.e k m := by
  simp only [AE.enc, out1, Impl.run, PMF.map_comp]; rfl

theorem decoded_length (M : Machine) (arg w : List Bool) (h : w ∈ ((M.run arg).map StreamCipher.dec1).support) :
    w.length ≤ M.time := by
  rw [PMF.support_map, Set.mem_image] at h
  obtain ⟨v,hv,rfl⟩ := h
  exact (length_dec1_le _).trans (length_le_time_of_mem _ _ _ hv)

theorem digest_length (C : CramerShoup.Comp) (s v w : List Bool) :
    (CramerShoup.dig C s (encodeTuple [v,w])).length ≤ Th C := by
  apply decoded_length _ (encodeTuple [pwH C,s,encodeTuple [v,w]])
  rw [hash_raw, PMF.support_pure]
  rfl

end Foundations.CSM
