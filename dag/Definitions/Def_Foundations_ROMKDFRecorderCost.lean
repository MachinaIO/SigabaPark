import Definitions.Def_Foundations_ROMKDFRecorder
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # Uniform polynomial cost of both KDF guessing machines
All bounds include the transition tables of the two handlers, the inlined adversary,
the bounded input sampler, and the selected-slot postprocessor. The polynomial is
chosen before the oracle parameters, the distinguisher, and the index. -/
namespace Foundations.ROMKDF.RecorderCost
open SigabaNeo SigabaNeo.Inline ROM MerkleBounds Recorder CacheEncoding

abbrev Args := ROM.Params × Machine 1
def width (a : Args) := a.1.maxInput+a.1.outLen+a.2.cost
abbrev P (f : Args → ℕ) := Poly width f

local infixl:65 " +ₚ " => Poly.add
local infixl:70 " *ₚ " => Poly.mul
local infixr:80 " ^ₚ " => Poly.pow
private abbrev c (k : ℕ) : P (fun _ => k) := MerkleBounds.const k

set_option maxHeartbeats 1500000 in
theorem both : ∃ C e : ℕ, ∀ (h : ROM.Params) (A : Machine 1),
    (machine h A).cost + (500000*GGMHM.KM*24^2)*(1+(machine h A).cost+A.time)^5 ≤
      C*(1+h.maxInput+h.outLen+A.cost)^e := by
  have hm : P (fun a => a.1.maxInput) := linear (by intro a; unfold width; omega)
  have hn : P (fun a => a.1.outLen) := linear (by intro a; unfold width; omega)
  have ha : P (fun a => a.2.cost) := linear (by intro a; unfold width; omega)
  have ht : P (fun a => a.2.time) := ha.of_le (fun a => by unfold Machine.cost; omega)
  have hp : P (fun a => LogPort.cap a.2.time) :=
    (ht *ₚ ((c 2 *ₚ ht) +ₚ c 1))
  have hc : P (fun a => (LogPort.machine a.2).cost) := by
    exact ((hp +ₚ c 29) *ₚ ((c 2 *ₚ ((ht +ₚ c 2) ^ₚ 2)) *ₚ ha)).of_le (fun a => LogPort.cost a.2)
  have hl : P (fun a => limit a.2) := hc.of_le (fun a => by unfold limit Machine.cost; omega)
  have n : P (fun a => calls a.2) := ht +ₚ c 1
  have eb : P (fun a => entryCap a.1) :=
    (((c 2 *ₚ hm) +ₚ (c 2 *ₚ hn)) +ₚ c 6)
  have ss : P (fun a => space a.1 a.2) :=
    ((((c 2 *ₚ (n *ₚ ((c 2 *ₚ eb) +ₚ c 1))) +ₚ (c 2 *ₚ (n *ₚ ((c 2 *ₚ hl) +ₚ c 1)))) +ₚ (c 2 *ₚ n)) +ₚ c 3)
  have rm : P (fun a => room a.1 (calls a.2) (limit a.2)) :=
    (c 100 *ₚ (((((ss +ₚ hl) +ₚ hm) +ₚ hn) +ₚ n) +ₚ c 2))
  have m0 : P (fun a => (lookup a.1 a.2).cost) := by
    exact ((c GGMHM.KM) *ₚ (((((((rm +ₚ (c 2 *ₚ ((c 8 *ₚ rm) +ₚ c 2))) +ₚ (c 3 *ₚ hn)) +ₚ (c 300 *ₚ (rm +ₚ c 1))) +ₚ hm) +ₚ (n *ₚ ((c 32 *ₚ eb) +ₚ c 25))) +ₚ c 83) ^ₚ 2)).of_le (fun a => HashHandler.cost a.1 (calls a.2) (limit a.2))
  have m1 : P (fun a => (read a.1 a.2).cost) := by
    exact ((c GGMHM.KM) *ₚ ((((((rm +ₚ (c 2 *ₚ ((c 8 *ₚ rm) +ₚ c 2))) +ₚ (c 3 *ₚ ((c 8 *ₚ rm) +ₚ c 2))) +ₚ (c 2 *ₚ hp)) +ₚ (c 2 *ₚ ((c 5 *ₚ rm) +ₚ c 2))) +ₚ c 7) ^ₚ 2)).of_le (fun a => ReadHandler.cost a.1 (calls a.2) (limit a.2) a.2.time)
  have x0 : P (fun a => GGMRoutine.XX (limit a.2) (space a.1 a.2) (lookup a.1 a.2)) := by
    exact (((hl +ₚ ss) +ₚ m0) +ₚ c 1)
  have x1 : P (fun a => GGMRoutine.XX (limit a.2) (space a.1 a.2) (read a.1 a.2)) := by
    exact (((hl +ₚ ss) +ₚ m1) +ₚ c 1)
  have tk (M : Args → Machine) (x : P (fun a => GGMRoutine.XX (limit a.2) (space a.1 a.2) (M a))) :
      P (fun a => GGMRoutine.tT (limit a.2) (space a.1 a.2) (M a)) := by
    exact (c 5703 *ₚ (x ^ₚ 2)).of_le (fun a => GGMRoutine.tT_le (limit a.2) (space a.1 a.2) (M a))
  have rt : P (fun a => clock a.1 a.2) := (tk _ x0).add (tk _ x1)
  have rc : P (fun a => replyCap a.1 a.2) := hn.add hp
  have st (M : Args → Machine) (x : P (fun a => GGMRoutine.XX (limit a.2) (space a.1 a.2) (M a))) :
      P (fun a => (node (limit a.2) (space a.1 a.2) (M a)).states) := by
    exact (c 3692 *ₚ (x ^ₚ 2)).of_le (fun a => GGMRoutine.states_routM_le (limit a.2) (space a.1 a.2) (M a) _)
  let Z := fun a : Args => 1+(9+(ports a.1 a.2 0).states)+(9+(ports a.1 a.2 1).states)
  have zs : P Z := by
    have sa : P (fun a => (ports a.1 a.2 0).states) := st _ x0
    have sb : P (fun a => (ports a.1 a.2 1).states) := st _ x1
    exact ((c 1 +ₚ (c 9 +ₚ sa)) +ₚ (c 9 +ₚ sb))
  have init : P (fun a => (enc (calls a.2) empty).length) :=
    ss.of_le (fun a => size _ _ _ _ (BoundedHost.initial ..))
  have fit : P (fun a => inlineFactor (ports a.1 a.2)) := by
    have sz : P (fun a => Nat.size (1+Z a)) :=
      (c 1 +ₚ zs).of_le (fun _ => GGMRoutine.size_le_self'' _)
    have equal (a : Args) : inlineFactor (ports a.1 a.2) =
        3^135*(1+Z a)*(13+8*2+4*129+Nat.size (1+Z a)) := by
      unfold inlineFactor Z; rw [Fin.sum_univ_two]
      change 3^135*(1+(1+((9+_)+(9+_))))*(_+Nat.size (1+(1+((9+_)+(9+_))))) = _
      simp only [Nat.add_assoc]
      rfl
    exact (((c (3^135)) *ₚ (c 1 +ₚ zs)) *ₚ ((c (13+8*2+4*129)) +ₚ sz)).of_le (fun a => (equal a).le)
  let y := fun a : Args => (LogPort.machine a.2).cost+2*(enc (calls a.2) empty).length+1
  have yw : P y :=
    ((hc +ₚ (c 2 *ₚ init)) +ₚ c 1)
  have sy : P (fun a => Nat.size (y a)) := yw.of_le (fun _ => GGMRoutine.size_le_self'' _)
  have co : P (fun a => (core a.1 a.2).cost) := by
    exact (((fit *ₚ (yw ^ₚ 2)) *ₚ sy) +ₚ ((((rt +ₚ (c 2 *ₚ rc)) +ₚ (c 4 *ₚ c 2)) +ₚ c 10) *ₚ yw)).of_le (fun a => Machine.cost_inlineOracle_le (LogPort.machine a.2)
      (ports a.1 a.2) (enc (calls a.2) empty) (clock a.1 a.2) (replyCap a.1 a.2))
  have pr : P (fun a => (InputTape.machine a.2.time a.1.outLen).cost) := by
    exact ((c (GGMHM.KM+6*3^42*65*241)) *ₚ (((ht +ₚ (c 8 *ₚ hn)) +ₚ c 8) ^ₚ 2)).of_le (fun a => InputTape.cost a.2.time a.1.outLen)
  have recorder : P (fun a => (machine a.1 a.2).cost) := by
    exact ((c 500000 *ₚ pr) *ₚ co).of_le (fun a => Machine.cost_andThenLin_le_mul (InputTape.machine a.2.time a.1.outLen)
      (core a.1 a.2))
  have total : P (fun a => (machine a.1 a.2).cost+
      (500000*GGMHM.KM*24^2)*(1+(machine a.1 a.2).cost+a.2.time)^5) := by
    exact (recorder +ₚ ((c (500000*GGMHM.KM*24^2)) *ₚ (((c 1 +ₚ recorder) +ₚ ht) ^ₚ 5)))
  obtain ⟨K,d,b⟩ := total
  exact ⟨K,d,fun h A => by simpa [width,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using b (h,A)⟩

end Foundations.ROMKDF.RecorderCost
