import Definitions.Def_Foundations_FDHSharedCache

/-! # Uniform cost of the closed two-port random-function simulator
The cost includes the bounded lazy cache, both copies of its transition
table, the initial tapes, and the full adversary. -/
namespace Foundations.FDHSharedCost
open SigabaNeo SigabaNeo.Inline ROM MerkleBounds ROMKDF ROMKDF.CacheEncoding FDHSharedCache
abbrev Args := ROM.Params × Machine 2
def width (a : Args) := a.1.maxInput+a.1.outLen+a.2.cost
abbrev P (f : Args → ℕ) := Poly width f

private abbrev c (k : ℕ) : P (fun _ => k) := MerkleBounds.const k

set_option maxHeartbeats 1500000 in
theorem uniform : ∃ K d : ℕ, ∀ a : Args, (machine a.1 a.2).cost≤K*(width a+1)^d := by
  have hm : P (fun a => a.1.maxInput) := linear (by intro a; unfold width; omega)
  have hn : P (fun a => a.1.outLen) := linear (by intro a; unfold width; omega)
  have ha : P (fun a => a.2.cost) := linear (by intro a; unfold width; omega)
  have ht : P (fun a => a.2.time) := ha.of_le (fun a => by unfold Machine.cost; omega)
  have hl := ht
  have n : P (fun a => calls a.2) := ht.add (c 1)
  have eb : P (fun a => entryCap a.1) := (((c 2).mul hm).add ((c 2).mul hn)).add (c 6)
  have cache := (c 2).mul (n.mul (((c 2).mul eb).add (c 1)))
  have log := (c 2).mul (n.mul (((c 2).mul hl).add (c 1)))
  have ss : P (fun a => space a.1 a.2) := (((cache.add log).add ((c 2).mul n)).add (c 3))
  have rm : P (fun a => room a.1 (calls a.2) a.2.time) := (c 100).mul (((((ss.add hl).add hm).add hn).add n).add (c 2))
  have parse := rm.add ((c 2).mul (((c 8).mul rm).add (c 2)))
  have work := ((parse.add ((c 3).mul hn)).add ((c 300).mul (rm.add (c 1)))).add hm
  have rows := n.mul (((c 32).mul eb).add (c 25))
  have m0 : P (fun a => (lookup a.1 a.2).cost) :=
    ((c GGMHM.KM).mul (((work.add rows).add (c 83)).pow 2)).of_le (fun a => HashHandler.cost a.1 (calls a.2) a.2.time)
  have x0 : P (fun a => GGMRoutine.XX a.2.time (space a.1 a.2) (lookup a.1 a.2)) := ((hl.add ss).add m0).add (c 1)
  have tk (M : Args → Machine) (x : P (fun a => GGMRoutine.XX a.2.time (space a.1 a.2) (M a))) :
      P (fun a => GGMRoutine.tT a.2.time (space a.1 a.2) (M a)) := by
    exact ((c 5703).mul (x.pow 2)).of_le (fun a => GGMRoutine.tT_le a.2.time (space a.1 a.2) (M a))
  have rt : P (fun a => clock a.1 a.2) := tk _ x0
  have rc := hn
  have st (M : Args → Machine) (x : P (fun a => GGMRoutine.XX a.2.time (space a.1 a.2) (M a))) :
      P (fun a => (node a.2.time (space a.1 a.2) (M a)).states) := by
    exact ((c 3692).mul (x.pow 2)).of_le (fun a => GGMRoutine.states_routM_le a.2.time (space a.1 a.2) (M a) _)
  let Z := fun a : Args => 1+(9+(ports a.1 a.2 0).states)+(9+(ports a.1 a.2 1).states)
  have zs : P Z := by
    have sa : P (fun a => (ports a.1 a.2 0).states) := st _ x0
    have sb : P (fun a => (ports a.1 a.2 1).states) := st _ x0
    exact ((c 1).add ((c 9).add sa)).add ((c 9).add sb)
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
  let y := fun a : Args => a.2.cost+2*(enc (calls a.2) empty).length+1
  have yw : P y :=
    (ha.add ((c 2).mul init)).add (c 1)
  have sy : P (fun a => Nat.size (y a)) := yw.of_le (fun _ => GGMRoutine.size_le_self'' _)
  have co : P (fun a => (machine a.1 a.2).cost) := by
    have table := (fit.mul (yw.pow 2)).mul sy
    have cycles := (((rt.add ((c 2).mul rc)).add ((c 4).mul (c 2))).add (c 10)).mul yw
    exact (table.add cycles).of_le (fun a => Machine.cost_inlineOracle_le a.2
      (ports a.1 a.2) (enc (calls a.2) empty) (clock a.1 a.2) a.1.outLen)
  exact co

end Foundations.FDHSharedCost
