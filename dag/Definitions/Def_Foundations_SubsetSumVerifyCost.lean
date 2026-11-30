import Definitions.Def_Foundations_SubsetSumVerifyTape

/-! Uniform costs for decoding variable public weights and checking the
candidate list. The work parameter charges each modular addition once,
using the measured syntax bounds of the modular-addition program. -/
namespace Foundations.SubsetSumVerifyTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo ModArith

def Fits (p : Prog 20) (c : ℕ) := p.size ≤ 4100*c ∧ ∀ L,
  lenBound p L ≤ L+c ∧ timeBound p L ≤ c*(400*(L+c+1)^2)

theorem loopFits {p : Prog 20} (hl : p.LoopFree) {c : ℕ} (hc : p.pcount≤c) : Fits p c := by
  constructor
  · have := DHM.size_le_of_loopFree hl; omega
  · intro L; have ht := timeBound_le_pcount p hl L
    refine ⟨(lenBound_le_pcount _ hl _).trans (by omega),ht.trans (Nat.mul_le_mul hc ?_)⟩
    have h : L+p.pcount ≤ L+c := by omega
    nlinarith [Nat.zero_le ((L+c)^2)]

theorem addFits : Fits mmAdd 1 := by
  constructor
  · decide
  · intro L
    have h : lenBound mmAdd L=L ∧ timeBound mmAdd L ≤ 359*(L+1)^2 ∧ mmAdd.size=4028 :=
      bounds_of _ (by rfl) rfl rfl rfl _
    refine ⟨by omega,h.2.1.trans ?_⟩
    simp only [one_mul]
    gcongr <;> omega

theorem seqFits {p r : Prog 20} {a b : ℕ} (hp : Fits p a) (hr : Fits r b) : Fits (p ⨾ r) (a+b) := by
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

theorem ifFits (i : Fin 20) {p r : Prog 20} {a b : ℕ} (hp : Fits p a) (hr : Fits r b) :
    Fits (.ifBit i p r) (a+b+1) := by
  constructor
  · simp only [size]; have := hp.1; have := hr.1; omega
  · intro L
    obtain ⟨l,t⟩ := hp.2 L
    obtain ⟨l',t'⟩ := hr.2 L
    refine ⟨by simp [lenBound]; omega,?_⟩
    have s : 1≤400*(L+(a+b+1)+1)^2 := Nat.succ_le_of_lt (by positivity)
    have u : timeBound p L ≤ a*(400*(L+(a+b+1)+1)^2) := t.trans (by gcongr <;> omega)
    have v : timeBound r L ≤ b*(400*(L+(a+b+1)+1)^2) := t'.trans (by gcongr <;> omega)
    simp only [timeBound]
    rw [Nat.add_mul (a+b) 1,Nat.add_mul a b,one_mul]
    omega

def scanCount (w n : ℕ) := n*(2*w+5)+1
def startCount (w : ℕ) := w+3
def searchCount (w n m : ℕ) := m*(startCount w+scanCount w n+3)+(n+1)
def initCount (w n : ℕ) := 2*w+1+(2*(n*w)+1)+(w+1)
def count (w n m : ℕ) := initCount w n+searchCount w n m

theorem scanFits (w n : ℕ) : Fits (scan w n) (scanCount w n) := by
  have l := NextBitHandler.moveFlags (5:Fin 20) 6 w
  have f : Fits (load w) (2*w+4) := loopFits (p := load w) ⟨trivial,trivial,trivial,l.1⟩ (by simp [load,pcount,l.2]; omega)
  induction n with
  | zero => exact loopFits (p := nop 0) trivial (by simp [scan,scanCount,nop,pcount])
  | succ n ih =>
    convert seqFits f (seqFits addFits ih) using 1 <;> first | rfl | skip
    unfold scanCount
    rw [Nat.succ_mul]; omega

theorem searchFits (w n m : ℕ) : Fits (search w n m) (searchCount w n m) := by
  have st : Fits (start w) (startCount w) :=
    loopFits (p := start w) ⟨trivial,trivial,loopFree_putW ..⟩ (by simp [start,pcount,startCount]; omega)
  have test : Fits (.prim (.eq 2 4 7)) 1 := loopFits (p := .prim (.eq 2 4 7)) trivial le_rfl
  have skip : Fits (nop 1) 1 := loopFits (p := nop 1) trivial le_rfl
  induction m with
  | zero => exact loopFits (loopFree_putW ..) (by simp [searchCount,pcount_putW])
  | succ m ih =>
    convert seqFits st (seqFits (scanFits w n) (seqFits test (ifFits 7 skip ih))) using 1 <;> first | rfl | skip
    unfold searchCount
    rw [Nat.succ_mul]; omega

theorem progFits (w n q m : ℕ) : Fits (program w n q m) (count w n m) := by
  have a := NextBitHandler.moveFlags (2:Fin 20) 0 w
  have b := NextBitHandler.moveFlags (8:Fin 20) 0 (n*w)
  exact seqFits (loopFits (p := init w n q) ⟨a.1,b.1,loopFree_putW ..⟩ (by simp [init,pcount,a.2,b.2,initCount]; omega)) (searchFits ..)

def budget (w n m : ℕ) :=
  let L := w+n*w+m*n
  let c := count w n m
  let S := 4100*c+4
  2*L+2+c*(400*(L+c+1)^2)+(2*(L+c)+2)+6*S*3^20*Machine.entryBits 20 S 0

theorem cost (w n q m : ℕ) : (machine w n q m).cost≤budget w n m := by
  let L := w+n*w+m*n
  let c := count w n m
  have f := progFits w n q m
  have hs : (program w n q m).size+4≤4100*c+4 := by have := f.1; omega
  have he : Machine.entryBits 20 ((program w n q m).size+4) 0 ≤ Machine.entryBits 20 (4100*c+4) 0 := by
    have := Nat.size_le_size hs; simp only [Machine.entryBits] at *; omega
  have ⟨l,t⟩ := f.2 L
  simp only [machine,cost_toMachine,totalTime,budget,pow_zero,Nat.mul_one]
  gcongr <;> first | exact he | exact hs | exact l | exact t

end Foundations.SubsetSumVerifyTape
