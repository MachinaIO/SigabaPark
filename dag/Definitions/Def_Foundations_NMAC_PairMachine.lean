import Definitions.Def_Foundations_NMAC_Separate
import Definitions.Def_Foundations_HashSign_Uniform

/-! # The randomized NMAC pair-selection machine

Given the encoded ordered list of queries, the machine samples two indices
at the reduction's clock width. A valid ordered pair produces the encoded
pair of separated oracle queries. Every rejected pair produces the empty word. -/
namespace Foundations.NMAC.PairMachine

open SigabaNeo Cslib Turing SigabaNeo.Tape.Prog Foundations.HashSignU

def keys (st : VTab) := st.map fun e => encodeTuple e.1
def table (st : VTab) := encodeTuple (keys st)
def tableBound (n m cap : ℕ) := cap*(2*Separate.wordBound n m+1)
def bits (A : Machine 1) := Nat.log 2 A.time+1

noncomputable def machine (n m : ℕ) (A : Machine 1) : Machine :=
  (PairSelect.sampleM (Separate.wordBound n m+1) (bits A) (tableBound n m A.time)).andThenLin
    (Separate.machine n m)

def output (n : ℕ) (st : VTab) (i j : ℕ) : List Bool :=
  if h : i < j ∧ j < st.length then
    let x := st[i].1
    let y := st[j].1
    let b := extB n x y
    encodeTuple [encodeTuple (x ++ [b]),encodeTuple (y ++ [b])]
  else []

private theorem length_table_aux (B : ℕ) (ws : List (List Bool))
    (h : ∀ w ∈ ws, w.length ≤ B) : (encodeTuple ws).length ≤ ws.length*(2*B+1) := by
  induction ws with
  | nil => simp [encodeTuple_nil]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun v hv => h v (by simp [hv]))
    rw [encodeTuple_cons,List.length_append,length_frame,List.length_cons,Nat.add_mul]
    omega

theorem run_machine (s k n m s' : ℕ) (A : Machine 1) (z) (hz : z ∈ (mu2 s k n m s' A).support) :
    (machine n m A).run (table z.2) =
      (NumberKit.expSampler (2^bits A) (bits A)).bind fun i =>
        (NumberKit.expSampler (2^bits A) (bits A)).map fun j => output n z.2 i j := by
  have valid := mu2_inputs s k n m s' A z hz
  have bounded : ∀ w ∈ keys z.2, w.length ≤ Separate.wordBound n m := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
    have h := valid e he
    rw [Separate.length_query n e.1 h.2]
    exact Nat.mul_le_mul_right _ h.1
  have htab : (table z.2).length ≤ tableBound n m A.time := by
    apply (length_table_aux _ _ bounded).trans
    apply Nat.mul_le_mul_right
    simpa [keys] using mu2_len s k n m s' A z hz
  rw [machine,Machine.run_andThenLin,table,PairSelect.run_sampleM _ _ _ _ htab
    (fun w hw => Nat.lt_succ_of_le (bounded w hw)),PMF.bind_bind]
  congr 1
  funext i
  rw [PMF.bind_map,← PMF.bind_pure_comp]
  congr 1
  funext j
  simp only [Function.comp_apply]
  by_cases ok : i < j ∧ j < z.2.length
  · have hlen : (keys z.2).length = z.2.length := List.length_map ..
    simp only [PairSelect.pairWord,dif_pos (show i < j ∧ j < (keys z.2).length by omega),
      output,dif_pos ok,keys,List.length_map,dif_pos ok,List.getElem_map]
    have hx := valid (z.2[i]) (List.getElem_mem _)
    have hy := valid (z.2[j]) (List.getElem_mem _)
    exact Separate.run_valid n m _ _ hx.1 hy.1 hx.2 hy.2
  · have hv : ¬ (i < j ∧ j < (keys z.2).length) := by simpa [keys] using ok
    simp only [PairSelect.pairWord,dif_neg hv,output,dif_neg ok,Separate.run_invalid]

set_option maxHeartbeats 4000000 in
theorem cost_uniform : ∃ c e : ℕ, ∀ (n m : ℕ) (A : Machine 1) (Z : ℕ),
    1 ≤ Z → n ≤ Z → m ≤ Z → A.cost ≤ Z → (machine n m A).cost ≤ c*Z^e := by
  apply Exists.intro; apply Exists.intro
  intro n m A Z hZ hn hm hA
  have htime : A.time ≤ A.cost := Nat.le_add_right _ _
  have hpow : 2^bits A ≤ 2*Z := (GGM.log_bounds A.time A.cost A.one_le_cost htime).2.trans
    (Nat.mul_le_mul_left _ hA)
  have hn' := hn.trans (pv (Z := Z))
  have hm' := hm.trans (pv (Z := Z))
  have ht := (htime.trans hA).trans (pv (Z := Z))
  have hp := hpow.trans (pb_mul (pc (Z := Z) 2) (pv (Z := Z)))
  have hb := (Nat.lt_two_pow_self (n := bits A)).le.trans hp
  apply (Machine.cost_andThenLin_le_mul _ _).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (PairSelect.cost_sampleM ..))
    (Separate.cost_machine ..)).trans
  unfold tableBound Separate.inputBound Separate.width Separate.wordBound
  repeat' (first | with_reducible assumption | with_reducible apply pb_pow |
    with_reducible apply pb_mul | with_reducible apply pb_add hZ | exact pc _)

end Foundations.NMAC.PairMachine
