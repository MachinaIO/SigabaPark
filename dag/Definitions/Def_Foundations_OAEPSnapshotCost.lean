import Definitions.Def_Foundations_OAEPSnapshotMachine
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # Uniform polynomial clock and description bound for the adaptive ROM snapshot machine -/
namespace Foundations.OAEPSnapshotCost
open SigabaNeo SigabaNeo.Inline ROM MerkleBounds ROMKDF CacheEncoding OAEPSnapshotHost OAEPSnapshotMachine
open ROMKDF.Recorder (node)

abbrev Args := ROM.Params × Machine 1
def width (a : Args) := a.1.maxInput+a.1.outLen+a.2.cost
abbrev P (f : Args → ℕ) := Poly width f

private abbrev c (k : ℕ) : P (fun _ => k) := MerkleBounds.const k

set_option maxHeartbeats 1500000 in
theorem uniform : ∃ C e : ℕ, ∀ (h : ROM.Params) (A : Machine 1),
    (machine h A).cost ≤
      C*(1+h.maxInput+h.outLen+A.cost)^e := by
  have hm : P (fun a => a.1.maxInput) := linear (by intro a; unfold width; omega)
  have hn : P (fun a => a.1.outLen) := linear (by intro a; unfold width; omega)
  have ha : P (fun a => a.2.cost) := linear (by intro a; unfold width; omega)
  have ht : P (fun a => a.2.time) := ha.of_le (fun a => by unfold Machine.cost; omega)
  have eb : P (fun a => entryCap a.1) :=
    ((((c 2).mul hm).add ((c 2).mul hn)).add (c 6))
  have hp : P (fun a => cap a.1 a.2.time) :=
    (ht.mul (((c 2).mul eb).add (c 1)))
  have hc : P (fun a => (wrapped a.1 a.2).cost) := by
    exact ((hp.add (c 29)).mul (((c 2).mul ((ht.add (c 2)).pow 2)).mul ha)).of_le (fun a => OAEPSnapshotHost.cost a.1 a.2)
  have hl : P (fun a => limit a.1 a.2) := hc.of_le (fun a => by unfold limit Machine.cost; omega)
  have n : P (fun a => calls a.2) := (ht.add (c 1))
  have ss : P (fun a => space a.1 a.2) :=
    (((((c 2).mul (n.mul (((c 2).mul eb).add (c 1)))).add ((c 2).mul (n.mul (((c 2).mul hl).add (c 1))))).add ((c 2).mul n)).add (c 3))
  have rm : P (fun a => room a.1 (calls a.2) (limit a.1 a.2)) :=
    ((c 100).mul (((((ss.add hl).add hm).add hn).add n).add (c 2)))
  have m0 : P (fun a => (lookup a.1 a.2).cost) := by
    exact ((c GGMHM.KM).mul (((((((rm.add ((c 2).mul (((c 8).mul rm).add (c 2)))).add ((c 3).mul hn)).add ((c 300).mul (rm.add (c 1)))).add hm).add (n.mul (((c 32).mul eb).add (c 25)))).add (c 83)).pow 2)).of_le (fun a => HashHandler.cost a.1 (calls a.2) (limit a.1 a.2))
  have m1 : P (fun a => (read a.1 a.2).cost) := by
    exact ((c GGMHM.KM).mul ((((((rm.add ((c 2).mul (((c 8).mul rm).add (c 2)))).add ((c 3).mul (((c 8).mul rm).add (c 2)))).add ((c 2).mul hp)).add ((c 2).mul (((c 5).mul rm).add (c 2)))).add (c 7)).pow 2)).of_le (fun a => OAEPSnapshotRead.cost a.1 (calls a.2) (limit a.1 a.2) (cap a.1 a.2.time))
  have x0 : P (fun a => GGMRoutine.XX (limit a.1 a.2) (space a.1 a.2) (lookup a.1 a.2)) := by
    exact (((hl.add ss).add m0).add (c 1))
  have x1 : P (fun a => GGMRoutine.XX (limit a.1 a.2) (space a.1 a.2) (read a.1 a.2)) := by
    exact (((hl.add ss).add m1).add (c 1))
  have tk (M : Args → Machine) (x : P (fun a => GGMRoutine.XX (limit a.1 a.2) (space a.1 a.2) (M a))) :
      P (fun a => GGMRoutine.tT (limit a.1 a.2) (space a.1 a.2) (M a)) := by
    exact ((c 5703).mul (x.pow 2)).of_le (fun a => GGMRoutine.tT_le (limit a.1 a.2) (space a.1 a.2) (M a))
  have rt : P (fun a => clock a.1 a.2) := (tk _ x0).add (tk _ x1)
  have rc : P (fun a => replyCap a.1 a.2) := hn.add hp
  have st (M : Args → Machine) (x : P (fun a => GGMRoutine.XX (limit a.1 a.2) (space a.1 a.2) (M a))) :
      P (fun a => (node (limit a.1 a.2) (space a.1 a.2) (M a)).states) := by
    exact ((c 3692).mul (x.pow 2)).of_le (fun a => GGMRoutine.states_routM_le (limit a.1 a.2) (space a.1 a.2) (M a) _)
  let Z := fun a : Args => 1+(9+(ports a.1 a.2 0).states)+(9+(ports a.1 a.2 1).states)
  have zs : P Z := by
    have sa : P (fun a => (ports a.1 a.2 0).states) := st _ x0
    have sb : P (fun a => (ports a.1 a.2 1).states) := st _ x1
    exact (((c 1).add ((c 9).add sa)).add ((c 9).add sb))
  have init : P (fun a => (enc (calls a.2) empty).length) :=
    ss.of_le (fun a => size _ _ _ _ (BoundedHost.initial ..))
  have fit : P (fun a => inlineFactor (ports a.1 a.2)) := by
    have sz : P (fun a => Nat.size (1+Z a)) :=
      ((c 1).add zs).of_le (fun _ => GGMRoutine.size_le_self'' _)
    have equal (a : Args) : inlineFactor (ports a.1 a.2) =
        3^135*(1+Z a)*(13+8*2+4*129+Nat.size (1+Z a)) := by
      unfold inlineFactor Z; rw [Fin.sum_univ_two]
      change 3^135*(1+(1+((9+_)+(9+_))))*(_+Nat.size (1+(1+((9+_)+(9+_))))) = _
      simp only [Nat.add_assoc]
      rfl
    exact (((c (3^135)).mul ((c 1).add zs)).mul ((c (13+8*2+4*129)).add sz)).of_le (fun a => (equal a).le)
  let y := fun a : Args => (wrapped a.1 a.2).cost+2*(enc (calls a.2) empty).length+1
  have yw : P y :=
    ((hc.add ((c 2).mul init)).add (c 1))
  have sy : P (fun a => Nat.size (y a)) := yw.of_le (fun _ => GGMRoutine.size_le_self'' _)
  have co : P (fun a => (machine a.1 a.2).cost) := by
    exact (((fit.mul (yw.pow 2)).mul sy).add ((((rt.add ((c 2).mul rc)).add ((c 4).mul (c 2))).add (c 10)).mul yw)).of_le (fun a => Machine.cost_inlineOracle_le (wrapped a.1 a.2)
      (ports a.1 a.2) (enc (calls a.2) empty) (clock a.1 a.2) (replyCap a.1 a.2))
  obtain ⟨K,d,b⟩ := co
  exact ⟨K,d,fun h A => by simpa [width,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using b (h,A)⟩

end Foundations.OAEPSnapshotCost
