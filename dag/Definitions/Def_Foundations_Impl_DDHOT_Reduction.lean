import Definitions.Def_Foundations_Impl_DDHOT_Hybrid
import Definitions.Def_Foundations_DH_Machines
import Definitions.Def_Foundations_Impl_ElGamal

open SigabaNeo Cslib Foundations Foundations.DDHOT NumberKit
open scoped ENNReal

/-!
# DDH reduction for the receiver view in Figure 23.17

The wrapper takes the three fixed-width encoded DDH elements, samples the receiver coins, constructs its view, and runs its distinguisher. The third exponent is used only through its group element.
-/
namespace Foundations.DDHOT

theorem scalar_val (P : DLog.ZpParams) (w : List Bool) :
    scalar P w = (Lattices.Algo.val w : ZMod P.q) := by
  induction w with
  | nil => simp [scalar, Lattices.Algo.val]
  | cons b w ih =>
    change scalar P w + scalar P w + _ = _
    cases b <;> simp [Lattices.Algo.val, ih] <;> ring

theorem uniform_cast (q : ℕ) [NeZero q] :
    (uniformZ q).map (fun n : ℕ => (n : ZMod q)) =
      Probability.PMF.uniformOfFintype (ZMod q) := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [uniformZ, PMF.map_comp]
    change (Probability.PMF.uniformOfFintype (Fin (n+1))).map _ = _
    convert Probability.PMF.uniformOfFintype_map_equiv (ZMod.finEquiv (n+1)).toEquiv using 2
    funext x
    exact ZMod.natCast_zmod_val (n := n+1) x

theorem scalar_bind (P : DLog.ZpParams) (t : ℕ) {X : Type} (F : ZMod P.q → PMF X) :
    (uniformWord t).bind (fun r => F (scalar P r)) =
      (expSampler P.q t).bind (fun a => F a) := by
  have e (r : List Bool) : scalar P r = ((Lattices.Algo.val r % P.q : ℕ) : ZMod P.q) := by
    rw [scalar_val, ZMod.natCast_mod]
  simp_rw [e]
  have he : (uniformWord t).map (fun r => Lattices.Algo.val r % P.q) = expSampler P.q t := by
    simpa [PMF.map_id, uniformWord] using DHM.DHImpl.map_coins t P.q id
  rw [← he, PMF.bind_map]
  rfl

noncomputable def kernel (P : DLog.ZpParams) (t : ℕ) (σ i j : Bool)
    (A : Machine) (δ β z : ZMod P.q) : PMF (List Bool) :=
  (uniformWord t).bind fun r =>
    A.run (encodeTuple [encBit σ, r, elt P δ, hybridReply P σ i j (scalar P r) β z])

def WrapperLaw (P : DLog.ZpParams) (t : ℕ) (σ i j : Bool) (A B : Machine) : Prop :=
  ∀ δ β z : ℕ, B.run (P.elt δ ++ P.elt β ++ P.elt z) = kernel P t σ i j A δ β z

noncomputable def game (P : DLog.ZpParams) (t : ℕ) (σ i j : Bool) (A : Machine)
    (D E : PMF ℕ) : PMF (List Bool) :=
  D.bind fun δ => E.bind fun β => kernel P t σ i j A δ β ((δ : ZMod P.q) * β)

theorem actual_game (P : DLog.ZpParams) (secBits t : ℕ) (I : Impl OT.sig)
    (h : Laws P secBits t I) (σ i j : Bool) (A : Machine) :
    (OT.receiverView (params secBits t) I [i] [j] σ).bind A.run =
      game P t σ i j A (expSampler P.q t) (expSampler P.q t) := by
  rw [(views_eq P secBits t I h σ i j).2]
  have hlen : uniformWord (2*t) = (uniformWord t).bind (fun a => (uniformWord t).map (a ++ ·)) := by
    rw [two_mul]; exact BitString.uniformList_add t t
  rw [hlen]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_apply]
  unfold game
  rw [← scalar_bind P t (fun δ => (expSampler P.q t).bind fun β =>
      kernel P t σ i j A δ β (δ * β))]
  apply Probability.PMF.bind_congr_on_support
  intro s hs
  rw [← scalar_bind P t (fun β => kernel P t σ i j A (scalar P s) β (scalar P s * β))]
  have hl := BitString.length_of_mem_support_uniformList hs
  simp [kernel, ← hl, Function.comp_def]

theorem real_game (P : DLog.ZpParams) (t : ℕ) (σ i j : Bool) (A B : Machine)
    (h : WrapperLaw P t σ i j A B) :
    P.desc.ddhReal.bind B.run = game P t σ i j A (uniformZ P.q) (uniformZ P.q) := by
  change (((uniformZ P.q).bind fun d => (uniformZ P.q).bind fun b =>
    PMF.pure (P.elt d ++ P.elt b ++ P.elt (d*b % P.q))).bind B.run) = _
  unfold WrapperLaw at h
  simp only [game, PMF.bind_bind, PMF.pure_bind, h, ZMod.natCast_mod, Nat.cast_mul]

set_option maxHeartbeats 1200000 in
theorem ideal_same (P : DLog.ZpParams) [NeZero P.q] (t : ℕ) (σ i j i' j' : Bool)
    (hm : (if σ then j else i) = (if σ then j' else i')) (A B B' : Machine)
    (h : WrapperLaw P t σ i j A B) (h' : WrapperLaw P t σ i' j' A B') :
    P.desc.ddhIdeal.bind B.run = P.desc.ddhIdeal.bind B'.run := by
  change (((uniformZ P.q).bind fun d => (uniformZ P.q).bind fun b =>
    (uniformZ P.q).bind fun z => PMF.pure (P.elt d ++ P.elt b ++ P.elt z)).bind B.run) =
    (((uniformZ P.q).bind fun d => (uniformZ P.q).bind fun b =>
    (uniformZ P.q).bind fun z => PMF.pure (P.elt d ++ P.elt b ++ P.elt z)).bind B'.run)
  unfold WrapperLaw at h h'
  simp only [PMF.bind_bind, PMF.pure_bind, h, h', kernel]
  congr 1; funext d; congr 1; funext b
  rw [PMF.bind_comm, PMF.bind_comm (uniformZ P.q)]
  congr 1; funext r
  let F := fun w => A.run (encodeTuple [encBit σ, r, elt P d, w])
  have eqn (i j : Bool) :
      (uniformZ P.q).bind (fun z => F (hybridReply P σ i j (scalar P r) b z)) =
      ((Cslib.Probability.PMF.uniformOfFintype (ZMod P.q)).map
        (hybridReply P σ i j (scalar P r) b)).bind F := by
    rw [← uniform_cast P.q]; simp [PMF.bind_map, PMF.map_comp, Function.comp_def]
  exact (eqn i j).trans ((congrArg (fun p => PMF.bind p F)
    (ideal_reply_eq P σ i j i' j' hm (scalar P r) b)).trans (eqn i' j').symm)

/-- Replacing the sender's two residue samples by exact uniform exponents
costs at most twice q / 2^t in the receiver's acceptance probability. -/
theorem actual_close (P : DLog.ZpParams) (hv : P.Valid) (secBits t : ℕ) (I : Impl OT.sig)
    (h : Laws P secBits t I) (σ i j : Bool) (A B : Machine) (hB : WrapperLaw P t σ i j A B) :
    |A.acceptProb (OT.receiverView (params secBits t) I [i] [j] σ) -
      B.acceptProb P.desc.ddhReal| ≤ 2 * ((P.q : ℝ) / 2^t) := by
  let D := expSampler P.q t
  let U := uniformZ P.q
  let F := fun (d b : ℕ) => kernel P t σ i j A d b ((d : ZMod P.q) * b)
  let acc := fun (p : PMF (List Bool)) => (p [true]).toReal
  let val := fun (p q : PMF ℕ) => acc (p.bind (fun d => q.bind (F d)))
  have step (K : ℕ → PMF (List Bool)) :
      |acc (D.bind K) - acc (U.bind K)| ≤ (P.q : ℝ) / 2^t := by
    simpa [acc, D, U, PMF.toOuterMeasure_apply_singleton] using
      ElGamal.close_of_le (ElGamal.one_le_c₀ P.q t) (expSampler_le hv.2.1.pos t)
        K ({[true]} : Set (List Bool))
  have e1 : |val D D - val U D| ≤ _ := step (fun d => D.bind (F d))
  have e2 : |val U D - val U U| ≤ (P.q : ℝ) / 2^t := by
    dsimp only [val]
    rw [PMF.bind_comm U D, PMF.bind_comm U U]
    exact step (fun b => U.bind (fun d => F d b))
  unfold Machine.acceptProb
  rw [actual_game P secBits t I h, real_game P t σ i j A B hB]
  change |val D D - val U U| ≤ _
  linarith [abs_sub_le (val D D) (val U D) (val U U)]

end Foundations.DDHOT
