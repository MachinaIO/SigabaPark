import Definitions.Def_Foundations_ROMKDFRecorder
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # An oracle-free simulator preserving the client's output
The bounded bit-string oracle is implemented by the recorder's actual
randomized hash handler. Its table lives on a shared work tape; the
simulator can be composed with any client that has already combined its
scheme ports into a single random-oracle client. -/
namespace Foundations.HybridROMNative
open SigabaNeo SigabaNeo.Tape SigabaNeo.Inline Cslib Turing ROM
open ROMKDF ROMKDF.Recorder CacheEncoding GGMRoutine

private theorem node_runs {σ : Type} (L E : ℕ) (M : Machine) (en : σ → Word)
    (F : Word → σ → PMF (Word × σ)) (q : Word) (s : σ) (hq : q.length≤L) (he : (en s).length≤E)
    (hlaw : M.run (encodeTuple [q,en s]) = (F q s).map (fun z => encodeTuple [z.1,en z.2])) :
    (node L E M).Runs (layout q [] (en s)) ((F q s).map fun z => layout q z.1 (en z.2)) := by
  have h := runsIn_routM L E M (tT L E M) q (en s) he
  rw [List.take_of_length_le (hq.trans (Nat.le_succ _)),hlaw,PMF.map_comp] at h
  have key : (F q s).map ((fun w => EtMR.G M q (Prog.run (stC (NN L E M))
        (Function.update (vA q (en s)) 41 w))) ∘ fun z => encodeTuple [z.1,en z.2]) =
      (F q s).map (fun z => layout q z.1 (en z.2)) := by
    apply Probability.PMF.map_congr_on_support
    intro z hz
    have hw : encodeTuple [z.1,en z.2] ∈ (M.run (encodeTuple [q,en s])).support := by
      rw [hlaw]; exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩
    have ht := ElGamalM.length_le_time_of_mem M _ _ hw
    rw [len_pair] at ht
    simp only [Function.comp_apply]
    rw [run_stC (NN L E M) _ _ z.1 (en z.2) (by unfold NN;omega) (by unfold NN;omega),← EtMR.layout_G]
  rw [key] at h
  exact h


abbrev callsN (t : ℕ) := t+1
noncomputable def port (h : ROM.Params) (t : ℕ) :=
  node t (storeCap h (callsN t) t) (HashHandler.machine h (callsN t) t)
noncomputable def machine (h : ROM.Params) (A : Machine 1) :=
  A.inlineOracle (fun _ => port h A.time) (enc (callsN A.time) empty)
    (port h A.time).time h.outLen

theorem law (h : ROM.Params) (A : Machine 1) (x : Word) :
    (machine h A).run x=(A.runWith (fun q => ROM.hash h true q.2) x empty).map Prod.fst := by
  rw [← BoundedHost.hash_law]
  apply Machine.run_inlineOracle A _ _ (enc (callsN A.time))
    (BoundedHost.Good h (callsN A.time) A.time) _ _ _ empty (BoundedHost.initial ..) x
  constructor
  · intro;exact le_rfl
  · intro o q s hq hs
    apply node_runs
    · exact hq
    · exact size _ _ _ _ hs
    · exact HashHandler.law _ _ _ _ _ (hq.trans (Nat.le_succ _)) hs
  · intro o q s hq hs z hz
    exact BoundedHost.step _ _ _ _ _ hq hs z hz

open MerkleBounds
abbrev Args := ROM.Params × Machine 1
def width (a : Args) := a.1.maxInput+a.1.outLen+a.2.cost
abbrev P (f : Args → ℕ) := Poly width f

set_option maxHeartbeats 4800000 in
theorem uniform : ∃ K d : ℕ,∀ h (A : Machine 1),
    (machine h A).cost≤K*(h.maxInput+h.outLen+A.cost+1)^d := by
  have ma : P (fun a => a.1.maxInput) := linear (by intro a; unfold width; omega)
  have w : P (fun a => a.1.outLen) := linear (by intro a; unfold width; omega)
  have a : P (fun a => a.2.cost) := linear (by intro a; unfold width; omega)
  have t : P (fun i => i.2.time) := a.of_le (fun i => Nat.le_add_right ..)
  have n : P (fun i => callsN i.2.time) := t.add (MerkleBounds.const 1)
  have e : P (fun i => entryCap i.1) := by unfold entryCap; with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have space : P (fun i => storeCap i.1 (callsN i.2.time) i.2.time) := by unfold storeCap; with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have rm : P (fun i => room i.1 (callsN i.2.time) i.2.time) := by unfold room; with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  let M := fun i : Args => HashHandler.machine i.1 (callsN i.2.time) i.2.time
  have mc : P (fun i => (M i).cost) := by
    change P (fun i => (HashHandler.machine i.1 (callsN i.2.time) i.2.time).cost)
    apply Poly.of_le _ (fun (i : Args) => HashHandler.cost i.1 (callsN i.2.time) i.2.time)
    unfold HashHandler.bound; with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have xx : P (fun i => XX i.2.time (storeCap i.1 (callsN i.2.time) i.2.time) (M i)) := by
    unfold XX; with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have clock : P (fun i => (port i.1 i.2.time).time) := by
    exact ((MerkleBounds.const 5703).mul (xx.pow 2)).of_le (fun (i : Args) =>
      tT_le i.2.time (storeCap i.1 (callsN i.2.time) i.2.time) (M i))
  have card : P (fun i => (port i.1 i.2.time).states) := by
    exact ((MerkleBounds.const 3692).mul (xx.pow 2)).of_le (fun (i : Args) =>
      states_routM_le i.2.time (storeCap i.1 (callsN i.2.time) i.2.time) (M i) _)
  let Z := fun i : Args => 1+(9+(port i.1 i.2.time).states)
  have z : P Z := by unfold Z; with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have sizeZ : P (fun i => Nat.size (1+Z i)) := ((MerkleBounds.const 1).add z).of_le (fun _ => size_le_self'' _)
  have factor : P (fun i => inlineFactor (fun _ : Fin 1 => port i.1 i.2.time)) := by
    have eq (i : Args) : inlineFactor (fun _ : Fin 1 => port i.1 i.2.time) =
        3^133*(1+Z i)*(13+8+4*129+Nat.size (1+Z i)) := by
      unfold inlineFactor Z; rw [Fin.sum_univ_one];rfl
    simp only [eq]; with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have init : P (fun i => (enc (callsN i.2.time) empty).length) :=
    space.of_le (fun i => size _ _ _ _ (BoundedHost.initial ..))
  let Y := fun i : Args => i.2.cost+2*(enc (callsN i.2.time) empty).length+1
  have y : P Y := by unfold Y; with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have sy : P (fun i => Nat.size (Y i)) := y.of_le (fun _ => size_le_self'' _)
  have final : P (fun i => (machine i.1 i.2).cost) := by
    let complexity := (((factor.mul (y.pow 2)).mul sy).add
      ((((clock.add ((MerkleBounds.const 2).mul w)).add (MerkleBounds.const (4*1))).add
        (MerkleBounds.const 10)).mul y))
    exact complexity.of_le (fun (i : Args) => Machine.cost_inlineOracle_le i.2
      (fun _ => port i.1 i.2.time) (enc (callsN i.2.time) empty) (port i.1 i.2.time).time i.1.outLen)
  obtain ⟨K,d,h⟩ := final
  exact ⟨K,d,fun p A => h (p,A)⟩
end Foundations.HybridROMNative
