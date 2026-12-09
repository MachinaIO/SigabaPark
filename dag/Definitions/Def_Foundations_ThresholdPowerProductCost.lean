import Definitions.Def_Foundations_ThresholdPowerProductTape

/-! Uniform machine cost for the modular product. The work parameter counts
base-word moves, public exponent bits and modular exponentiation calls. -/
namespace Foundations.ThresholdPowerProductTape
open SigabaNeo SigabaNeo.Tape Prog SigabaNeo.Lattices.Algo ModArith

def Budget (p : Prog 29) (c : ℕ) := p.size≤18000*c ∧ ∀ L, lenBound p L≤L+c ∧
  timeBound p L≤c*(2000*(L+c+1)^4)

theorem straight {p : Prog 29} (hl : p.LoopFree) {c : ℕ} (hc : p.pcount≤c) : Budget p c := by
  constructor
  · have := DHM.size_le_of_loopFree hl; omega
  · intro L
    have ht := timeBound_le_pcount p hl L
    refine ⟨(lenBound_le_pcount _ hl _).trans (by omega),ht.trans (Nat.mul_le_mul hc ?_)⟩
    have h : L+p.pcount ≤ L+c := by omega
    have hr : L+c+1 ≤ (L+c+1)^4 := Nat.le_self_pow (by decide) _
    omega

theorem combineBudget {p r : Prog 29} {a b : ℕ} (hp : Budget p a) (hr : Budget r b) :
    Budget (p ⨾ r) (a+b) := by
  constructor
  · simp only [size]; have := hp.1; have := hr.1; omega
  · intro L
    obtain ⟨l,t⟩ := hp.2 L
    obtain ⟨l',t'⟩ := hr.2 (lenBound p L)
    refine ⟨by simp [lenBound]; omega,?_⟩
    simp only [timeBound,Nat.add_mul]
    apply Nat.add_le_add
    · exact t.trans (by gcongr <;> omega)
    · exact t'.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

def count (w : ℕ) : List (List Bool) → ℕ
  | [] => 1
  | e::es => (2*w+e.length+5)+count w es

theorem steps_budget (w : ℕ) (es : List (List Bool)) : Budget (steps w es) (count w es) := by
  have coreB : Budget core 1 := by
    constructor
    · simp [core,size_map,(bounds_powModP 0).2.2]
    · intro L; have h := bounds_powModP L
      simp only [core,lenBound_map,timeBound_map,h.1,one_mul]
      exact ⟨by omega,h.2.1.trans (by gcongr <;> omega)⟩
  induction es with
  | nil => exact straight (p := nop 4) trivial le_rfl
  | cons e es ih =>
    have mf := NextBitHandler.moveFlags (1:Fin 29) 28 w
    have f : Budget (putW (2:Fin 29) e) (e.length+1) := straight (loopFree_putW ..) (pcount_putW ..).le
    have stepB := combineBudget (straight (p := .prim (.clear (1:Fin 29))) trivial (c := 1) le_rfl)
      (combineBudget (straight mf.1 mf.2.le) (combineBudget f (combineBudget coreB
      (straight (p := .prim (.copy (4:Fin 29) 0)) trivial (c := 1) le_rfl))))
    change Budget _ ((2*w+e.length+5)+count w es)
    convert combineBudget stepB ih using 1 <;> first | rfl | omega

def work (w : ℕ) (es : List (List Bool)) := 2*w+3+count w es

theorem cost (w p : ℕ) (es : List (List Bool)) :
    (machine w p es).cost ≤ 100000000000000000000000000*(es.length*w+work w es+10)^5 := by
  let L := es.length*w
  let c := work w es
  have setupB : Budget (setup w p) (2*w+3) := straight (p := setup w p)
    ⟨trivial,loopFree_putW ..,loopFree_putW ..⟩ (by simp [setup,pcount,pcount_putW]; omega)
  have f : Budget (program w p es) c := combineBudget setupB (steps_budget ..)
  have hs : (program w p es).size+4≤18000*c+4 := by have := f.1; omega
  have he : Machine.entryBits 29 ((program w p es).size+4) 0 ≤ 120+(18000*c+4) := by
    have hz : ((program w p es).size+4).size≤(program w p es).size+4 := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [Machine.entryBits,Nat.size_zero,Nat.mul_zero,Nat.add_zero]
    omega
  obtain ⟨l,t⟩ := f.2 L
  simp only [machine,cost_toMachine,totalTime,pow_zero,Nat.mul_one]
  change 2*L+2+timeBound _ L+(2*lenBound _ L+2)+_ ≤ 100000000000000000000000000*(L+c+10)^5
  calc
    _ ≤ 2*L+2+c*(2000*(L+c+1)^4)+(2*(L+c)+2)+6*(18000*c+4)*3^29*(120+(18000*c+4)) := by gcongr
    _ ≤ _ := by ring_nf; omega

end Foundations.ThresholdPowerProductTape
