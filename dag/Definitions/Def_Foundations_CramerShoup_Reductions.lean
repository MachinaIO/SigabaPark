import Definitions.Def_Foundations_CramerShoup_Hops

/-!
# The Cramer–Shoup scheme `E_CS`: the reductions of Theorem 12.9, as laws

Boneh–Shoup (v0.6), proof of Theorem 12.9 (p. 490–493). The four wrappers of the theorem, for a
fixed challenge bit `b` (the book's single wrappers guess `b`; fixed-bit wrappers avoid a random
bit and a comparison in the machine, as in `Def_Foundations_Impl_ElGamal`), are interfaces here:

* `DDHLaw` (`B_ddh`, (12.22)): on `g^α ‖ g^β ‖ g^γ`, `B` draws the rest of the key with `D`, plays
  the challenger with `v = g^β`, `w = g^γ`, `k ← H(v, v^σ w^τ)` and the real decryption, and
  outputs `[true]` with the probability that `A` outputs `1`. `ddhReal_accept`,
  `ddhIdeal_accept`: it accepts the real and the random triple with the probabilities of Games 1
  and 2 (with uniform `α, β`).
* `TCRLaw` (`B_tcr`, (12.25)): `B` commits to `(v, w)`, receives the key `s` of `H'`, plays
  Game 3 (with `α, β, γ ← D`, the real decryption), and outputs a colliding `(v̂, ŵ)` when `A`
  submits one: it wins Attack Game 8.5 with at least the probability of the flag `Coll`.
* `KDFLaw` (`B_kdf`, (12.29)): on the KDF challenge `(x, z)` with `x = g^β`, `B` draws `α, γ ← D`
  and the rest of the key, and plays the challenger with the key `k = z`, with the rule of Game 5.
  `kdfReal_eq`, `kdfIdeal_eq`: it plays Game 6 and Game 7.
* `CipherLaw` (`B_s`, (12.30)): against the 1CCA challenger of `E_s` with the key `k`, `B` draws
  `α, β, γ ← D` and the rest of the key, forwards `A`'s encryption query and its decryption
  queries with the challenge prefix to its own challenger, and answers the others with the rule of
  Game 7. `cipher_eq`: its 1CCA experiment is Game 7 with `k ←R {0,1}^ℓ`.
-/

namespace Foundations

open SigabaNeo Cslib DLog NumberKit
open scoped ENNReal

namespace CramerShoup

variable (C : Comp)

/-- **The law of the DDH wrapper** `B` of `A` for the bit `b`. -/
def DDHLaw (b : Bool) (A : Machine 2) (D : PMF ℕ) (B : Machine) : Prop :=
  ∀ α β γ : ℕ, B.run (C.P.elt α ++ C.P.elt β ++ C.P.elt γ) [true] =
    ((restLaw C D).bind fun R => (kReal C R β γ).bind fun k =>
      run C b A α R β γ k (dqReal C α R β γ) (badNone α R β γ)).toOuterMeasure win

/-- **The law of the TCR wrapper** `B` of `A` for the bit `b`: it wins Attack Game 8.5 with at
least the probability that `A` submits a `Coll` query in Game 3 (real decryption, all exponents
from `D`). -/
def TCRLaw (b : Bool) (A : Machine 2) (D : PMF ℕ) (B : Machine 1) : Prop :=
  pr (game C b A D D (fun _ _ => D) D (kReal C) (dqReal C) (badColl C)) flag ≤
    prob (TCRHash.tcrExp C.pH C.hH B) fun w => w = true

/-- **The law of the KDF wrapper** `B` of `A` for the bit `b`. -/
def KDFLaw (b : Bool) (A : Machine 2) (D : PMF ℕ) (B : Machine) : Prop :=
  ∀ (β : ℕ) (z : List Bool), z.length = C.pK.zLen →
    B.run (encodeTuple [KDF.paramsWord C.pK, C.P.elt β, z]) [true] =
      (D.bind fun α => D.bind fun γ => (restLaw C D).bind fun R =>
        run C b A α R β γ z (dqL C α R β γ) (badNone α R β γ)).toOuterMeasure win

/-- **The law of the cipher adversary** `B` built from `A`. -/
def CipherLaw (A : Machine 2) (D : PMF ℕ) (B : Machine 2) : Prop :=
  ∀ (b : Bool) (z : List Bool), z.length = C.pC.keyLen →
    pr (B.runWith (AE.ccaOracle C.pC C.e true b z) (Cipher.paramsWord C.pC) []) win =
      pr (D.bind fun α => D.bind fun β => D.bind fun γ => (restLaw C D).bind fun R =>
        run C b A α R β γ z (dqL C α R β γ) (badNone α R β γ)) win

/-- The DDH wrapper on the real triple plays Game 1 with uniform `α, β`. -/
theorem ddhReal_accept {b : Bool} {A : Machine 2} {D : PMF ℕ} {B : Machine}
    (hB : DDHLaw C b A D B) :
    B.acceptProb C.P.desc.ddhReal =
      pr (game C b A (uniformZ C.P.q) (uniformZ C.P.q) (gDH C) D (kReal C) (dqReal C) badNone)
        win := by
  unfold Machine.acceptProb pr game gDH
  have e0 : C.P.desc.ddhReal = (uniformZ C.P.q).bind fun α => (uniformZ C.P.q).bind fun β =>
      PMF.pure (C.P.elt α ++ C.P.elt β ++ C.P.elt (α * β % C.P.q)) := rfl
  rw [e0]
  simp only [PMF.bind_bind, PMF.pure_bind]
  congr 1
  refine ElGamal.bind_apply_eq_outer _ _ _ _ fun α _ => ?_
  exact ElGamal.bind_apply_eq_outer _ _ _ _ fun β _ => hB α β _

/-- The DDH wrapper on the random triple plays Game 2 with uniform `α, β`. -/
theorem ddhIdeal_accept {b : Bool} {A : Machine 2} {D : PMF ℕ} {B : Machine}
    (hB : DDHLaw C b A D B) :
    B.acceptProb C.P.desc.ddhIdeal =
      pr (game C b A (uniformZ C.P.q) (uniformZ C.P.q) (gU C) D (kReal C) (dqReal C) badNone)
        win := by
  unfold Machine.acceptProb pr game gU
  have e0 : C.P.desc.ddhIdeal = (uniformZ C.P.q).bind fun α => (uniformZ C.P.q).bind fun β =>
      (uniformZ C.P.q).bind fun γ => PMF.pure (C.P.elt α ++ C.P.elt β ++ C.P.elt γ) := rfl
  rw [e0]
  simp only [PMF.bind_bind, PMF.pure_bind]
  congr 1
  refine ElGamal.bind_apply_eq_outer _ _ _ _ fun α _ => ?_
  refine ElGamal.bind_apply_eq_outer _ _ _ _ fun β _ => ?_
  exact ElGamal.bind_apply_eq_outer _ _ _ _ fun γ _ => hB α β γ

/-- Game 6 with `α, γ ← D`, `β ←R Z_q`, drawn in the order of the KDF challenge. -/
theorem game_kHid_comm (b : Bool) (A : Machine 2) (D : PMF ℕ)
    (dq : ℕ → Rest → ℕ → ℕ → List Bool → PMF (List Bool))
    (bad : ℕ → Rest → ℕ → ℕ → List Bool → Prop) :
    game C b A D (uniformZ C.P.q) (fun _ _ => D) D (kHid C) dq bad =
      (uniformZ C.P.q).bind fun β => (uniformZ C.P.q).bind fun δ =>
        (KDF.eval C.pK C.h (C.P.elt β) (C.P.elt δ)).bind fun z =>
          D.bind fun α => D.bind fun γ => (restLaw C D).bind fun R =>
            run C b A α R β γ z (dq α R β γ) (bad α R β γ) := by
  unfold game kHid
  simp only [PMF.bind_bind]
  rw [PMF.bind_comm D]
  refine congrArg _ (funext fun β => ?_)
  -- move `δ` and then `z` to the front
  have m1 : ∀ {X Y Z : Type} (μ : PMF X) (ν : PMF Y) (f : X → Y → PMF Z),
      μ.bind (fun a => ν.bind (f a)) = ν.bind (fun y => μ.bind fun a => f a y) :=
    fun μ ν f => PMF.bind_comm μ ν f
  simp only [m1 (restLaw C D) (uniformZ C.P.q), m1 D (uniformZ C.P.q)]
  refine congrArg _ (funext fun δ => ?_)
  simp only [m1 (restLaw C D) (KDF.eval C.pK C.h (C.P.elt β) (C.P.elt δ)),
    m1 D (KDF.eval C.pK C.h (C.P.elt β) (C.P.elt δ))]

/-- The KDF wrapper on the real challenge plays Game 6. -/
theorem kdfReal_eq (hv : C.P.Valid) {secK zLen : ℕ} (hK : C.pK = ElGamal.kdfParams C.P secK zLen)
    (hWD : KDF.WellDefined C.pK C.h) {b : Bool} {A : Machine 2} {D : PMF ℕ} {B : Machine}
    (hB : KDFLaw C b A D B) :
    KDF.kdfProb C.pK C.h false B =
      pr (game C b A D (uniformZ C.P.q) (fun _ _ => D) D (kHid C) (dqL C) badNone) win := by
  have hq : 1 ≤ C.P.q := hv.2.1.one_lt.le
  rw [game_kHid_comm]
  unfold KDF.kdfProb KDF.challenge pr
  rw [ElGamal.prob_eq_true, hK, ElGamal.uniformX_kdfParams C.P hv,
    ElGamal.uniformY_kdfParams C.P hv, ← hK]
  simp only [Bool.false_eq_true, ite_false, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  congr 1
  refine ElGamal.bind_apply_eq_outer _ _ _ _ fun β hβ => ?_
  refine ElGamal.bind_apply_eq_outer _ _ _ _ fun δ hδ => ?_
  refine ElGamal.bind_apply_eq_outer _ _ _ _ fun z hz => ?_
  refine hB β z ?_
  rw [hK] at hWD hz ⊢
  exact ElGamal.length_of_mem_support_eval hWD
    (ElGamal.elt_mem_groupSet C.P (ElGamal.lt_of_mem_support_uniformZ hq hβ))
    (ElGamal.elt_mem_groupSet C.P (ElGamal.lt_of_mem_support_uniformZ hq hδ)) hz

/-- Game 7 with `α, γ ← D`, `β ←R Z_q`, drawn in the order of the KDF challenge. -/
theorem game_kIdl_comm (b : Bool) (A : Machine 2) (Dβ D : PMF ℕ)
    (dq : ℕ → Rest → ℕ → ℕ → List Bool → PMF (List Bool))
    (bad : ℕ → Rest → ℕ → ℕ → List Bool → Prop) :
    game C b A D Dβ (fun _ _ => D) D (kIdl C) dq bad =
      Dβ.bind fun β => (uniformWord C.pC.keyLen).bind fun z =>
          D.bind fun α => D.bind fun γ => (restLaw C D).bind fun R =>
            run C b A α R β γ z (dq α R β γ) (bad α R β γ) := by
  unfold game kIdl
  rw [PMF.bind_comm D]
  refine congrArg _ (funext fun β => ?_)
  have m1 : ∀ {X Y Z : Type} (μ : PMF X) (ν : PMF Y) (f : X → Y → PMF Z),
      μ.bind (fun a => ν.bind (f a)) = ν.bind (fun y => μ.bind fun a => f a y) :=
    fun μ ν f => PMF.bind_comm μ ν f
  simp only [m1 (restLaw C D) (uniformWord C.pC.keyLen), m1 D (uniformWord C.pC.keyLen)]

/-- The KDF wrapper on the ideal challenge plays Game 7 (`β ←R Z_q`). -/
theorem kdfIdeal_eq (hv : C.P.Valid) {secK zLen : ℕ} (hK : C.pK = ElGamal.kdfParams C.P secK zLen)
    (hlen : C.pC.keyLen = C.pK.zLen) {b : Bool} {A : Machine 2} {D : PMF ℕ} {B : Machine}
    (hB : KDFLaw C b A D B) :
    KDF.kdfProb C.pK C.h true B =
      pr (game C b A D (uniformZ C.P.q) (fun _ _ => D) D (kIdl C) (dqL C) badNone) win := by
  rw [game_kIdl_comm]
  unfold KDF.kdfProb KDF.challenge pr
  rw [ElGamal.prob_eq_true, hK, ElGamal.uniformX_kdfParams C.P hv,
    ElGamal.uniformY_kdfParams C.P hv, ← hK, hlen]
  simp only [ite_true, PMF.bind_map, PMF.bind_bind, Function.comp_def, PMF.bind_const]
  congr 1
  refine ElGamal.bind_apply_eq_outer _ _ _ _ fun β _ => ?_
  refine ElGamal.bind_apply_eq_outer _ _ _ _ fun z hz => ?_
  exact hB β z (BitString.length_of_mem_support_uniformList hz)

/-- Game 7 with all exponents from `D`, the key drawn first. -/
theorem game_kIdl_key (b : Bool) (A : Machine 2) (D : PMF ℕ)
    (dq : ℕ → Rest → ℕ → ℕ → List Bool → PMF (List Bool))
    (bad : ℕ → Rest → ℕ → ℕ → List Bool → Prop) :
    game C b A D D (fun _ _ => D) D (kIdl C) dq bad =
      (uniformWord C.pC.keyLen).bind fun z => D.bind fun α => D.bind fun β => D.bind fun γ =>
        (restLaw C D).bind fun R => run C b A α R β γ z (dq α R β γ) (bad α R β γ) := by
  unfold game kIdl
  have m1 : ∀ {X Y Z : Type} (μ : PMF X) (ν : PMF Y) (f : X → Y → PMF Z),
      μ.bind (fun a => ν.bind (f a)) = ν.bind (fun y => μ.bind fun a => f a y) :=
    fun μ ν f => PMF.bind_comm μ ν f
  simp only [m1 (restLaw C D) (uniformWord C.pC.keyLen), m1 D (uniformWord C.pC.keyLen)]

/-- The cipher adversary's 1CCA experiment is Game 7 with all exponents from `D`. -/
theorem cipher_eq {A : Machine 2} {D : PMF ℕ} {B : Machine 2} (hB : CipherLaw C A D B)
    (b : Bool) :
    outputsOne (AE.ccaExp C.pC C.e true b B) =
      pr (game C b A D D (fun _ _ => D) D (kIdl C) (dqL C) badNone) win := by
  rw [game_kIdl_key]
  unfold outputsOne prob AE.ccaExp pr
  congr 1
  rw [show {x : List Bool × List (List Bool) | x.1 = [true]} = win from rfl]
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ (uniformWord C.pC.keyLen).support
  swap
  · rw [(PMF.apply_eq_zero_iff _ z).mpr hz, zero_mul, zero_mul]
  congr 1
  have := hB b z (BitString.length_of_mem_support_uniformList hz)
  unfold pr at this
  exact (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top ENNReal.one_ne_top
    (ElGamal.outer_le_one _ _)) (ne_top_of_le_ne_top ENNReal.one_ne_top
    (ElGamal.outer_le_one _ _))).mp this

end CramerShoup

end Foundations
