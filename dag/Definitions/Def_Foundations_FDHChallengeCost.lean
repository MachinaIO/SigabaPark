import Definitions.Def_Foundations_FDHChallengeCache

/-! # Uniform cost for loading a challenge into the private ROM
The width charges the hardwired public input and chosen address, the supplied
challenge packet, both hash widths, and the entire two-channel machine. -/
namespace Foundations.FDHChallengeCost
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape SigabaNeo.Tape.Prog ROM MerkleBounds
open ROMKDF CacheEncoding FDHSharedCache FDHChallengeCache GGMHM GlueP ElGamalM
structure Args where
  h : ROM.Params
  A : Machine 2
  input : Word
  m : Word
  V : ℕ
def width (a : Args) := a.h.maxInput+a.h.outLen+a.A.cost+a.input.length+a.m.length+a.V
abbrev P (f : Args → ℕ) := Poly width f
private abbrev c (k : ℕ) : P (fun _ => k) := MerkleBounds.const k
private theorem composition (M N : Args → Machine) (hm : P (fun a => (M a).cost))
    (hn : P (fun a => (N a).cost)) : P (fun a => ((M a).andThenLin (N a)).cost) :=
  (((c 500000).mul hm).mul hn).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
set_option maxHeartbeats 1500000 in
theorem uniform : ∃ K d : ℕ,∀ a : Args,
    (packet a.h a.A a.input a.m a.V).cost≤K*(width a+1)^d := by
  have hm : P (fun a => a.h.maxInput) := linear (by intro a; unfold width; omega)
  have hn : P (fun a => a.h.outLen) := linear (by intro a; unfold width; omega)
  have ha : P (fun a => a.A.cost) := linear (by intro a; unfold width; omega)
  have ht : P (fun a => a.A.time) := ha.of_le (fun a => by unfold Machine.cost; omega)
  have hl := ht
  have n : P (fun a => calls a.A) := ht.add (c 1)
  have eb : P (fun a => entryCap a.h) := (((c 2).mul hm).add ((c 2).mul hn)).add (c 6)
  have cache := (c 2).mul (n.mul (((c 2).mul eb).add (c 1)))
  have log := (c 2).mul (n.mul (((c 2).mul hl).add (c 1)))
  have ss : P (fun a => space a.h a.A) := (((cache.add log).add ((c 2).mul n)).add (c 3))
  have rm : P (fun a => room a.h (calls a.A) a.A.time) := (c 100).mul (((((ss.add hl).add hm).add hn).add n).add (c 2))
  have parse := rm.add ((c 2).mul (((c 8).mul rm).add (c 2)))
  have work := ((parse.add ((c 3).mul hn)).add ((c 300).mul (rm.add (c 1)))).add hm
  have rows := n.mul (((c 32).mul eb).add (c 25))
  have m0 : P (fun a => (lookup a.h a.A).cost) :=
    ((c GGMHM.KM).mul (((work.add rows).add (c 83)).pow 2)).of_le (fun a => HashHandler.cost a.h (calls a.A) a.A.time)
  have x0 : P (fun a => GGMRoutine.XX a.A.time (space a.h a.A) (lookup a.h a.A)) := ((hl.add ss).add m0).add (c 1)
  have tk (M : Args → Machine) (x : P (fun a => GGMRoutine.XX a.A.time (space a.h a.A) (M a))) :
      P (fun a => GGMRoutine.tT a.A.time (space a.h a.A) (M a)) := by
    exact ((c 5703).mul (x.pow 2)).of_le (fun a => GGMRoutine.tT_le a.A.time (space a.h a.A) (M a))
  have rt : P (fun a => clock a.h a.A) := tk _ x0
  have rc := hn
  have st (M : Args → Machine) (x : P (fun a => GGMRoutine.XX a.A.time (space a.h a.A) (M a))) :
      P (fun a => (node a.A.time (space a.h a.A) (M a)).states) := by
    exact ((c 3692).mul (x.pow 2)).of_le (fun a => GGMRoutine.states_routM_le a.A.time (space a.h a.A) (M a) _)
  let Z := fun a : Args => 1+(9+(ports a.h a.A 0).states)+(9+(ports a.h a.A 1).states)
  have zs : P Z := by
    have sa : P (fun a => (ports a.h a.A 0).states) := st _ x0
    have sb : P (fun a => (ports a.h a.A 1).states) := st _ x0
    exact ((c 1).add ((c 9).add sa)).add ((c 9).add sb)

  have wl : P (fun a => a.input.length) := linear (by intro a;unfold width;omega)
  have ml : P (fun a => a.m.length) := linear (by intro a;unfold width;omega)
  have vl : P (fun a => a.V) := linear (by intro a;unfold width;omega)
  have sz : P (fun a => Nat.size (Z a)) := zs.of_le (fun _ => GGMRoutine.size_le_self'' _)
  have ld : P (fun a => linDescFactor (ports a.h a.A)) := by
    have eq (a : Args) : linDescFactor (ports a.h a.A) =
        360*3^135*(Z a+4)*(4*135+14+Nat.size (Z a)) := by
      unfold linDescFactor Z;rw [Fin.sum_univ_two]
      change 360*3^135*((1+((9+_)+(9+_)))+4)*(4*135+14+Nat.size (1+((9+_)+(9+_)))) = _
      simp only [Nat.add_assoc]
    exact (((c (360*3^135)).mul (zs.add (c 4))).mul ((c (4*135+14)).add sz)).of_le (fun a => (eq a).le)
  have plus := wl.add (c 2)
  have fix : P (fun a => fixFactor a.input.length) := plus.mul
    ((plus.of_le (fun _ => GGMRoutine.size_le_self'' _)).add (c 1))
  have dr : P (fun a => (driver a.h a.A a.input).cost) := by
    have tab := ((c 10).mul ld).mul fix
    have cyc := ((rt.add ((c 2).mul hn)).add (c 8)).add (c 17)
    have init := ((tab.add cyc).add ((c 4).mul ss)).add (c 21)
    exact (init.mul ha).of_le (fun a => Machine.cost_inlineOracleInit_le a.A _ _ _ _ _)
  have tt (M : Args → Machine) (hh : P (fun a => (M a).cost)) : P (fun a => (M a).time) :=
    hh.of_le (fun a => (M a).time_le_cost)
  have up : P (fun a => (LamportPostU.unpack (driver a.h a.A a.input).time).cost) := by
    let t := tt _ dr
    have x := ((c 4).mul t).add (c 1)
    have y := ((c 11).mul t).add (c 1)
    have z := (c 2).mul (((c 5).mul t).add (c 2))
    have total := ((((t.add x).add y).add x).add z).add (c 2)
    exact ((c KM).mul (total.pow 2)).of_le (fun a => LamportPostU.unpack_cost _)
  have sel (v : Args → ℕ) (j : ℕ) (hv : P v) : P (fun a => (SlotTape.machine (v a) j).cost) :=
    ((c KM).mul (((hv.add ((c (j+1)).mul (((c 8).mul hv).add (c 14)))).add (c 1)).pow 2)).of_le
      (fun a => SlotTape.cost _ _)
  have init : P (fun a => (initM a.m a.A.time (a.h.maxInput+a.h.outLen+1)).cost) := by
    have b := (hm.add hn).add (c 1)
    exact ((c KM).mul (((c 1000).mul (((b.add ml).add ht).add (c 1))).pow 2)).of_le (fun a => by
      apply (cost_pM_le _ (flags ..).1 _).trans
      apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
      simp [prepare,pcount,pcount_putW,pcount_frmL,unary,GGM.length_encodeTuple'];omega)
  exact composition _ _ (sel _ 2 vl) (composition _ _ (composition _ _ init dr)
    (composition _ _ up (sel _ 0 (tt _ up))))
end Foundations.FDHChallengeCost
