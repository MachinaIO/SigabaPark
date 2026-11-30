import Definitions.Def_Foundations_CramerShoup_MBase

/-!
# Invoking the component machines of Cramer–Shoup

The input of each call contains a framed component input followed by saved
state. The component's raw output replaces its input frame. The continuation
laws account for decoding that output, including the default values assigned
to malformed outputs by the implementation interface.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog

variable (C : CramerShoup.Comp)

/-- Execute a component on the first frame and feed the result and saved state to the next stage. -/
noncomputable def call (M next : Machine) : Machine := (Carry.onFirst M (nn C)).andThenLin next

theorem run_call {α : Type} (M next : Machine) (arg save : List Bool) (read : List Bool → α)
    (cont : α → PMF (List Bool)) (h : (MultiTapeTM.frame arg ++ save).length ≤ nn C)
    (hnext : ∀ w ∈ (M.run arg).support, next.run (MultiTapeTM.frame w ++ save) = cont (read w)) :
    (call C M next).run (MultiTapeTM.frame arg ++ save) = ((M.run arg).map read).bind cont := by
  rw [call, Machine.run_andThenLin, Carry.run_onFirst M _ _ _ h, PMF.bind_map, PMF.bind_map]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ hnext

theorem cost_call (t : ℕ) (M next : Machine) (hM : M.cost ≤ X C t) :
    (call C M next).cost ≤ (500000 * 16052472 * X C t ^ 2) * next.cost := by
  have hn := nn_le C t
  have h1 := one_le_X C t
  have hf : Carry.onFirstFactor (nn C) ≤ 16052472 * X C t := by unfold Carry.onFirstFactor; omega
  have hm := (Carry.cost_onFirst_le M (nn C)).trans (Nat.mul_le_mul hf hM)
  unfold call
  calc
    _ ≤ 500000 * (Carry.onFirst M (nn C)).cost * next.cost := Machine.cost_andThenLin_le_mul _ _
    _ ≤ 500000 * (16052472 * X C t * X C t) * next.cost :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
    _ = _ := by ring

theorem deterministic_call {M next : Machine} (hM : M.Deterministic) (hnext : next.Deterministic) :
    (call C M next).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst _ hM _) hnext

theorem run_hashCall (next : Machine) (s v w save : List Bool) (cont : List Bool → PMF (List Bool)) :
    let arg := encodeTuple [pwH C, s, encodeTuple [v,w]]
    let M := C.hH.machine TCRHash.Alg.hash
    (MultiTapeTM.frame arg ++ save).length ≤ nn C →
    (∀ z ∈ (M.run arg).support, next.run (MultiTapeTM.frame z ++ save) = cont (StreamCipher.dec1 z)) →
    (call C M next).run (MultiTapeTM.frame arg ++ save) = cont (CramerShoup.dig C s (encodeTuple [v,w])) := by
  intro arg M hb hn
  rw [run_call C M next arg save StreamCipher.dec1 cont hb hn]
  have h := CramerShoup.hash_eq_dig C s (encodeTuple [v,w])
  simp only [TCRHash.hash, out1, Impl.run, PMF.map_comp] at h
  change (M.run arg).map StreamCipher.dec1 = _ at h
  rw [h, PMF.pure_bind]

theorem run_kdfCall (next : Machine) (v z save : List Bool) (cont : List Bool → PMF (List Bool)) :
    let arg := encodeTuple [pwK C,v,z]
    let M := C.h.machine KDF.Alg.eval
    (MultiTapeTM.frame arg ++ save).length ≤ nn C →
    (∀ w ∈ (M.run arg).support, next.run (MultiTapeTM.frame w ++ save) = cont (StreamCipher.dec1 w)) →
    (call C M next).run (MultiTapeTM.frame arg ++ save) = (KDF.eval C.pK C.h v z).bind cont := by
  intro arg M hb hn
  rw [run_call C M next arg save StreamCipher.dec1 cont hb hn]
  simp only [KDF.eval, out1, Impl.run, PMF.map_comp]
  rfl

theorem run_symEncCall (next : Machine) (k m save : List Bool) (cont : List Bool → PMF (List Bool)) :
    let arg := encodeTuple [pwC C,k,m]
    let M := C.e.machine AE.Alg.enc
    (MultiTapeTM.frame arg ++ save).length ≤ nn C →
    (∀ w ∈ (M.run arg).support, next.run (MultiTapeTM.frame w ++ save) = cont (StreamCipher.dec1 w)) →
    (call C M next).run (MultiTapeTM.frame arg ++ save) = (AE.enc C.pC C.e k m).bind cont := by
  intro arg M hb hn
  rw [run_call C M next arg save StreamCipher.dec1 cont hb hn]
  simp only [AE.enc, out1, Impl.run, PMF.map_comp]
  rfl

theorem run_symDecCall (next : Machine) (k c save : List Bool)
    (cont : List Bool × List Bool → PMF (List Bool)) :
    let arg := encodeTuple [pwC C,k,c]
    let M := C.e.machine AE.Alg.dec
    (MultiTapeTM.frame arg ++ save).length ≤ nn C →
    (∀ w ∈ (M.run arg).support, next.run (MultiTapeTM.frame w ++ save) = cont (dec2 w)) →
    (call C M next).run (MultiTapeTM.frame arg ++ save) = (AE.dec C.pC C.e k c).bind cont := by
  intro arg M hb hn
  rw [run_call C M next arg save dec2 cont hb hn]
  simp only [AE.dec, out2, Impl.run, PMF.map_comp]
  rfl

theorem component_costs (t : ℕ) :
    (C.hH.machine TCRHash.Alg.hash).cost ≤ X C t ∧ (C.h.machine KDF.Alg.eval).cost ≤ X C t ∧
    (C.e.machine AE.Alg.enc).cost ≤ X C t ∧ (C.e.machine AE.Alg.dec).cost ≤ X C t := by
  unfold X TCRHash.cost KDF.cost AE.cost Machine.cost
  omega

end Foundations.CSM
