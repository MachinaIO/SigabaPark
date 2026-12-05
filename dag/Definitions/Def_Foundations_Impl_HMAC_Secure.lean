import Definitions.Def_Foundations_Impl_HMAC

/-!
# Security of the two-key nest and of HMAC (Boneh–Shoup Section 8.7), law level

Boneh–Shoup (v0.6), Section 8.7.1 (pp. 308–309): "If `hbot` and `htop` are secure PRFs, then so
is the two-key nest", and Section 8.7.2 (p. 310) for HMAC, whose derived keys need a stronger
assumption on `htop` (here: the derived key pair is pseudorandom, `IsKD` with `PRG.Secure`). The
constructions and the identities "nest = NMAC_hbot on derived keys" are in
`Def_Foundations_Impl_HMAC`. NMAC's own security (Theorem 6.7) is a hypothesis here (a separate
node).

## The hybrids (two-key nest)

For an adversary `A` running on the word `pw` and a key pair `K ∈ {0,1}^{2c}`, `keyGame pw A K` is
the output law of `A` against the challenger of Attack Game 4.2 on `X^{≤ℓ}` answering with
`NMAC_hbot(K, ·)`.

* Hybrid 0, the real nest: `k₁, k₂ ←R {0,1}^b`, `K = htop(k₁, IV) ‖ htop(k₂, IV)` (`nest_real`).
* Hybrid 1: `u ←R {0,1}^c`, `k₂ ←R {0,1}^b`, `K = u ‖ htop(k₂, IV)`.
* Hybrid 2: `K ←R {0,1}^{2c}`, which is the real NMAC game.
* Hybrid 3: the ideal game (fresh uniform answers), the same for the nest and for NMAC.

The adversaries (`TopRed1`, `TopRed2`: PRF adversaries of `htop`, one query `IV`; `NmacRed`: an
NMAC adversary that runs `A` on the nest's parameter word):

* `B₁` queries `IV`, gets `y`, draws `k₂`, and runs `A` against `NMAC_hbot(y ‖ htop(k₂, IV), ·)`:
  Experiment 0 is hybrid 0, Experiment 1 is hybrid 1 (`y = f(IV)` for `f ←R Funs`, uniform:
  `bind_point`);
* `B₂` draws `u`, queries `IV`, gets `y`, runs `A` against `NMAC_hbot(u ‖ y, ·)`: hybrids 1 and 2;
* `B₃` is `A` run on the nest's parameter word: hybrids 2 and 3.

`nest_adv_eq`: `PRFadv[A, nest] = PRFadv[B₁, htop] + PRFadv[B₂, htop] + PRFadv[B₃, NMAC]`
(signed), the book's argument. `nest_secure_of_reduction`: if `htop` has `λ_t` bits, NMAC_hbot has
`λ_N` bits, every `A` has such `B₁, B₂, B₃` of cost at most `R · cost A`, and
`2^{λ' + 4} · R ≤ 2^{λ_t}`, `2^{λ' + 4} · R ≤ 2^{λ_N}`, the nest has `λ'` bits.

## HMAC

`B` is a PRG adversary against the key derivation `kdFun` (`KdRed`): on `r ∈ {0,1}^{2c}` it runs
`A` against `NMAC_hbot(r, ·)`. Experiment 0 (`r = kdFun(k)`) is the real HMAC game
(`hmacFun_eq`), Experiment 1 (`r` uniform) is the real NMAC game. `hmac_adv_eq`:
`PRFadv[A, HMAC] = PRGadv[B, kdFun] + PRFadv[B₃, NMAC]`; `hmac_secure_of_reduction`: the bound in
bits, with the same conditions.

The machines `B₁, B₂, B₃, B` and their costs are separate nodes (they evaluate `h` through the
machines of `hbot`/`htop` and inline `A`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Foundations.HMAC

open SigabaNeo Cslib
open scoped ENNReal

variable (s : Setting)

/-! ### Generic lemmas -/

/-- The probability of output `1`. -/
theorem outputsOne_eq {σ : Type} (r : PMF (List Bool × σ)) :
    outputsOne r = ((r.map Prod.fst) [true]).toReal := by
  unfold outputsOne prob
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 2

/-- The challenger on `X^{≤ℓ}` reads only the block length and the maximal number of blocks. -/
theorem vlOracle_params {p p' : PrefixFreePRF.Params} (h1 : p.blockLen = p'.blockLen)
    (h2 : p.maxBlocks = p'.maxBlocks) : VarPRF.vlOracle p = VarPRF.vlOracle p' := by
  obtain ⟨a1, b1, c1, d1, e1⟩ := p
  obtain ⟨a2, b2, c2, d2, e2⟩ := p'
  simp only at h1 h2
  subst h1 h2
  rfl

/-- **The value of a uniform random function at a point is uniform.** -/
theorem bind_point {α : Type} {n m : ℕ} (x : Fin n → Bool) (Φ : List Bool → PMF α) :
    (Probability.PMF.uniformOfFintype (PRF.Funs n m)).bind (fun f => Φ (PRF.funWord (f x))) =
      (uniformWord m).bind Φ := by
  classical
  rw [← Probability.PMF.uniformOfFintype_map_equiv (Equiv.piSplitAt x _).symm, PMF.bind_map,
    ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  change _ = (BitString.uniformList m).bind Φ
  rw [BitString.uniformList, PMF.bind_map]
  congr 1
  funext a
  rw [PMF.bind_map]
  simp only [Function.comp_def, Equiv.piSplitAt_symm_apply, dite_true]
  exact PMF.bind_const _ _

/-- `B` against the PRF challenger with the function `F(k, ·)` of a deterministic PRF. -/
theorem prfExp_real (pF : PRF.Params) (f : Impl PRF.sig) (F : List Bool → List Bool → List Bool)
    (hF : NMAC.Computes pF f F) (B : Machine 1) :
    (PRF.prfExp pF (PRF.realFun pF f) B).map Prod.fst =
      (uniformWord pF.keyLen).bind fun k =>
        (B.runWith (PRF.evalOracle pF.inLen fun x => PMF.pure (F k x)) (PRF.paramsWord pF) ()).map
          Prod.fst := by
  unfold PRF.prfExp PRF.realFun
  rw [PMF.map_bind, PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have hk' : k.length = pF.keyLen := BitString.length_of_mem_support_uniformList hk
  simp only [Function.comp_apply]
  congr 2
  funext q u
  unfold PRF.evalOracle
  split_ifs with hq
  · rw [hF k q.2 hk' hq]
  · rfl

/-- `B` against the PRF challenger with a uniform random function. -/
theorem prfExp_ideal (pF : PRF.Params) (B : Machine 1) :
    (PRF.prfExp pF (PRF.idealFun pF) B).map Prod.fst =
      (Probability.PMF.uniformOfFintype (PRF.Funs pF.inLen pF.outLen)).bind fun f =>
        (B.runWith (PRF.evalOracle pF.inLen fun x =>
          PMF.pure (PRF.funWord (f (PRF.wordFun pF.inLen x)))) (PRF.paramsWord pF) ()).map
          Prod.fst := by
  unfold PRF.prfExp PRF.idealFun
  rw [PMF.map_bind, PMF.bind_map]
  rfl

/-! ### The hybrids -/

/-- The input parameters of all the games (`X = {0,1}^b`, at most `ℓ` blocks). -/
def inParams : PrefixFreePRF.Params := nestParams s 0

/-- **`A` against NMAC_hbot with the key pair `K`**, running on the word `pw`. -/
noncomputable def keyGame (pw : List Bool) (hf : List Bool → List Bool → List Bool) (A : Machine 1)
    (K : List Bool) : PMF (List Bool) :=
  (A.runWith (VarPRF.vlOracle (inParams s)
    (fun xs => PMF.pure (NMAC.nmacFun hf s.chainLen s.fpad K xs))) pw []).map Prod.fst

/-- The ideal game (fresh uniform answers in `{0,1}^c`), running on the word `pw`. -/
noncomputable def idealOut (pw : List Bool) (A : Machine 1) : PMF (List Bool) :=
  (A.runWith (VarPRF.vlOracle (inParams s) (fun _ => uniformWord s.chainLen)) pw []).map Prod.fst

/-- Hybrid 0: the derived keys `htop(k₁, IV) ‖ htop(k₂, IV)`. -/
noncomputable def hyb0 (pw : List Bool) (hf : List Bool → List Bool → List Bool) (A : Machine 1) :
    PMF (List Bool) :=
  (uniformWord s.blockLen).bind fun k1 => (uniformWord s.blockLen).bind fun k2 =>
    keyGame s pw hf A (hf s.iv k1 ++ hf s.iv k2)

/-- Hybrid 1: `u ‖ htop(k₂, IV)` for a uniform `u`. -/
noncomputable def hyb1 (pw : List Bool) (hf : List Bool → List Bool → List Bool) (A : Machine 1) :
    PMF (List Bool) :=
  (uniformWord s.chainLen).bind fun u => (uniformWord s.blockLen).bind fun k2 =>
    keyGame s pw hf A (u ++ hf s.iv k2)

/-- Hybrid 2: a uniform key pair. -/
noncomputable def hyb2 (pw : List Bool) (hf : List Bool → List Bool → List Bool) (A : Machine 1) :
    PMF (List Bool) :=
  (uniformWord (s.chainLen + s.chainLen)).bind fun K => keyGame s pw hf A K

theorem ideal_eq (p : PrefixFreePRF.Params) (h1 : p.blockLen = s.blockLen)
    (h2 : p.maxBlocks = s.maxBlocks) (h3 : p.outLen = s.chainLen) (pw : List Bool) (A : Machine 1) :
    (VarPRF.vlExp pw p (PrefixFreePRF.idealFun p) A).map Prod.fst = idealOut s pw A := by
  unfold VarPRF.vlExp PrefixFreePRF.idealFun idealOut
  rw [PMF.pure_bind, vlOracle_params (p' := inParams s) h1 h2, h3]

/-! ### The reduction laws -/

/-- **`B₁`** (a PRF adversary of `htop`): against a function `φ` with `φ(IV) ∈ {0,1}^c`, it outputs as `A` against
`NMAC_hbot(φ(IV) ‖ htop(k₂, IV), ·)` for a uniform `k₂`. -/
def TopRed1 (secBits : ℕ) (pw : List Bool) (hf : List Bool → List Bool → List Bool)
    (A B : Machine 1) : Prop :=
  ∀ φ : List Bool → List Bool, (φ s.iv).length = s.chainLen →
    (B.runWith (PRF.evalOracle s.chainLen fun x => PMF.pure (φ x))
      (PRF.paramsWord (topParams s secBits)) ()).map Prod.fst =
      (uniformWord s.blockLen).bind fun k2 => keyGame s pw hf A (φ s.iv ++ hf s.iv k2)

/-- **`B₂`** (a PRF adversary of `htop`): against a function `φ` with `φ(IV) ∈ {0,1}^c`, it outputs as `A` against
`NMAC_hbot(u ‖ φ(IV), ·)` for a uniform `u`. -/
def TopRed2 (secBits : ℕ) (pw : List Bool) (hf : List Bool → List Bool → List Bool)
    (A B : Machine 1) : Prop :=
  ∀ φ : List Bool → List Bool, (φ s.iv).length = s.chainLen →
    (B.runWith (PRF.evalOracle s.chainLen fun x => PMF.pure (φ x))
      (PRF.paramsWord (topParams s secBits)) ()).map Prod.fst =
      (uniformWord s.chainLen).bind fun u => keyGame s pw hf A (u ++ φ s.iv)

/-- **`B₃`** (an adversary on `X^{≤ℓ}` with the parameters `p`): `A` run on the word `pw`. -/
def NmacRed (p : PrefixFreePRF.Params) (pw : List Bool) (A B : Machine 1) : Prop :=
  ∀ g : List (List Bool) → PMF (List Bool),
    B.runWith (VarPRF.vlOracle p g) (PrefixFreePRF.paramsWord p) [] = A.runWith (VarPRF.vlOracle p g) pw []

/-- **`B`** (a PRG adversary of the key derivation): on `r ∈ {0,1}^{2c}` it outputs as `A` against
`NMAC_hbot(r, ·)`. -/
def KdRed (secBits : ℕ) (pw : List Bool) (hf : List Bool → List Bool → List Bool) (A : Machine 1)
    (B : Machine) : Prop :=
  ∀ r : List Bool, r.length = s.chainLen + s.chainLen →
    B.run (PRG.challengeWord (kdParams s secBits) r) = keyGame s pw hf A r

/-! ### The steps -/

section Steps

variable (pw : List Bool) (hf : List Bool → List Bool → List Bool) (A : Machine 1)

theorem hyb1_eq_bind_comm :
    hyb1 s pw hf A = (uniformWord s.blockLen).bind fun k2 => (uniformWord s.chainLen).bind fun u =>
      keyGame s pw hf A (u ++ hf s.iv k2) := by
  unfold hyb1
  exact PMF.bind_comm _ _ _

theorem hyb2_eq_split :
    hyb2 s pw hf A = (uniformWord s.chainLen).bind fun u => (uniformWord s.chainLen).bind fun v =>
      keyGame s pw hf A (u ++ v) := by
  unfold hyb2
  change (BitString.uniformList (s.chainLen + s.chainLen)).bind _ = _
  rw [BitString.uniformList_add, PMF.bind_bind]
  congr 1
  funext u
  rw [PMF.bind_map]
  rfl

theorem top1_real (secBits : ℕ) (ht : Impl PRF.sig) (hT : IsTop s secBits hf ht)
    (hlen : ∀ a, a.length = s.blockLen → (hf s.iv a).length = s.chainLen) (B : Machine 1)
    (hB : TopRed1 s secBits pw hf A B) :
    (PRF.prfExp (topParams s secBits) (PRF.realFun (topParams s secBits) ht) B).map Prod.fst =
      hyb0 s pw hf A := by
  rw [prfExp_real _ ht _ hT]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun k hk =>
    hB (fun x => hf x k) (hlen k (BitString.length_of_mem_support_uniformList hk))

theorem top1_ideal (secBits : ℕ) (B : Machine 1) (hB : TopRed1 s secBits pw hf A B) :
    (PRF.prfExp (topParams s secBits) (PRF.idealFun (topParams s secBits)) B).map Prod.fst =
      hyb1 s pw hf A := by
  rw [prfExp_ideal]
  have e : (fun f : PRF.Funs s.chainLen s.chainLen =>
      (B.runWith (PRF.evalOracle s.chainLen fun x =>
        PMF.pure (PRF.funWord (f (PRF.wordFun s.chainLen x)))) (PRF.paramsWord (topParams s secBits))
        ()).map Prod.fst) = fun f => (uniformWord s.blockLen).bind fun k2 =>
        keyGame s pw hf A (PRF.funWord (f (PRF.wordFun s.chainLen s.iv)) ++ hf s.iv k2) :=
    funext fun f => hB (fun x => PRF.funWord (f (PRF.wordFun s.chainLen x))) (PRF.funWord_length _)
  show (Probability.PMF.uniformOfFintype (PRF.Funs s.chainLen s.chainLen)).bind (fun f =>
    (B.runWith (PRF.evalOracle s.chainLen fun x =>
      PMF.pure (PRF.funWord (f (PRF.wordFun s.chainLen x)))) (PRF.paramsWord (topParams s secBits))
      ()).map Prod.fst) = _
  rw [e]
  exact bind_point (PRF.wordFun s.chainLen s.iv) fun y => (uniformWord s.blockLen).bind fun k2 =>
    keyGame s pw hf A (y ++ hf s.iv k2)

theorem top2_real (secBits : ℕ) (ht : Impl PRF.sig) (hT : IsTop s secBits hf ht)
    (hlen : ∀ a, a.length = s.blockLen → (hf s.iv a).length = s.chainLen) (B : Machine 1)
    (hB : TopRed2 s secBits pw hf A B) :
    (PRF.prfExp (topParams s secBits) (PRF.realFun (topParams s secBits) ht) B).map Prod.fst =
      hyb1 s pw hf A := by
  rw [prfExp_real _ ht _ hT, hyb1_eq_bind_comm]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun k hk =>
    hB (fun x => hf x k) (hlen k (BitString.length_of_mem_support_uniformList hk))

theorem top2_ideal (secBits : ℕ) (B : Machine 1) (hB : TopRed2 s secBits pw hf A B) :
    (PRF.prfExp (topParams s secBits) (PRF.idealFun (topParams s secBits)) B).map Prod.fst =
      hyb2 s pw hf A := by
  rw [prfExp_ideal, hyb2_eq_split, PMF.bind_comm (uniformWord s.chainLen)]
  have e : (fun f : PRF.Funs s.chainLen s.chainLen =>
      (B.runWith (PRF.evalOracle s.chainLen fun x =>
        PMF.pure (PRF.funWord (f (PRF.wordFun s.chainLen x)))) (PRF.paramsWord (topParams s secBits))
        ()).map Prod.fst) = fun f => (uniformWord s.chainLen).bind fun u =>
        keyGame s pw hf A (u ++ PRF.funWord (f (PRF.wordFun s.chainLen s.iv))) :=
    funext fun f => hB (fun x => PRF.funWord (f (PRF.wordFun s.chainLen x))) (PRF.funWord_length _)
  show (Probability.PMF.uniformOfFintype (PRF.Funs s.chainLen s.chainLen)).bind (fun f =>
    (B.runWith (PRF.evalOracle s.chainLen fun x =>
      PMF.pure (PRF.funWord (f (PRF.wordFun s.chainLen x)))) (PRF.paramsWord (topParams s secBits))
      ()).map Prod.fst) = _
  rw [e]
  exact bind_point (PRF.wordFun s.chainLen s.iv) fun y => (uniformWord s.chainLen).bind fun u =>
    keyGame s pw hf A (u ++ y)

theorem nmac_real (secBits' : ℕ) (implN : Impl PRF.sig)
    (hN : NMAC.IsNMAC (botParams s 0) s.maxBlocks secBits' s.fpad hf implN) (B : Machine 1)
    (hB : NmacRed (nmacBotParams s 0 secBits') pw A B) :
    (VarPRF.vlExp (PrefixFreePRF.paramsWord (nmacBotParams s 0 secBits')) (nmacBotParams s 0 secBits')
      (PrefixFreePRF.realFun (nmacBotParams s 0 secBits') implN) B).map Prod.fst =
      hyb2 s pw hf A := by
  unfold VarPRF.vlExp PrefixFreePRF.realFun hyb2
  rw [PMF.map_bind, PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro K hK
  have hK' : K.length = s.chainLen + s.chainLen := BitString.length_of_mem_support_uniformList hK
  simp only [Function.comp_apply]
  rw [VarPRF.vlOracle_congr (nmacBotParams s 0 secBits')
    (g := PrefixFreePRF.eval (nmacBotParams s 0 secBits') implN K) (g' := fun xs => PMF.pure (NMAC.nmacFun hf s.chainLen s.fpad K xs))
    fun xs hxs => hN K xs hK' hxs, hB, keyGame,
    vlOracle_params (p := nmacBotParams s 0 secBits') (p' := inParams s) rfl rfl]

theorem nmac_ideal (secBits' : ℕ) (B : Machine 1)
    (hB : NmacRed (nmacBotParams s 0 secBits') pw A B) :
    (VarPRF.vlExp (PrefixFreePRF.paramsWord (nmacBotParams s 0 secBits')) (nmacBotParams s 0 secBits')
      (PrefixFreePRF.idealFun (nmacBotParams s 0 secBits')) B).map Prod.fst =
      idealOut s pw A := by
  unfold VarPRF.vlExp PrefixFreePRF.idealFun idealOut
  rw [PMF.pure_bind, hB, vlOracle_params (p' := inParams s) rfl rfl]
  rfl

theorem nest_real (secBits' : ℕ) (impl : Impl PRF.sig) (hI : IsNest s secBits' hf impl)
    (hlen : ∀ a, a.length = s.blockLen → (hf s.iv a).length = s.chainLen) :
    (VarPRF.vlExp pw (nestParams s secBits') (PrefixFreePRF.realFun (nestParams s secBits') impl)
      A).map Prod.fst = hyb0 s pw hf A := by
  unfold VarPRF.vlExp PrefixFreePRF.realFun hyb0
  rw [PMF.map_bind, PMF.bind_map]
  change (BitString.uniformList (s.blockLen + s.blockLen)).bind _ = _
  rw [show (BitString.uniformList (s.blockLen + s.blockLen)).bind _ =
      (BitString.uniformList (s.blockLen + s.blockLen)).bind fun k =>
        keyGame s pw hf A (hf s.iv (k.take s.blockLen) ++ hf s.iv (k.drop s.blockLen)) from
    Probability.PMF.bind_congr_on_support _ _ _ fun k hk => by
      have hk' : k.length = s.blockLen + s.blockLen :=
        BitString.length_of_mem_support_uniformList hk
      have ht : (k.take s.blockLen).length = s.blockLen := by simp [hk']
      simp only [Function.comp_apply]
      rw [VarPRF.vlOracle_congr _
        (g' := fun xs => PMF.pure (NMAC.nmacFun hf s.chainLen s.fpad (derive s hf k) xs))
        fun xs hxs => by rw [hI k xs hk' hxs, nestFun_eq s hf k (hlen _ ht)], keyGame,
        vlOracle_params (p' := inParams s) rfl rfl]
      rfl]
  exact BitString.uniformList_bind_split s.blockLen s.blockLen fun k1 k2 =>
    keyGame s pw hf A (hf s.iv k1 ++ hf s.iv k2)

end Steps

/-! ### The advantage -/

/-- **The hybrid argument for the two-key nest**: `PRFadv[A, nest] = PRFadv[B₁, htop] +
PRFadv[B₂, htop] + PRFadv[B₃, NMAC_hbot]` (signed). -/
theorem nest_adv_eq (secBits secBits' secBitsN : ℕ) (hf : List Bool → List Bool → List Bool)
    (ht implN impl : Impl PRF.sig) (hT : IsTop s secBits hf ht)
    (hN : NMAC.IsNMAC (botParams s 0) s.maxBlocks secBitsN s.fpad hf implN)
    (hI : IsNest s secBits' hf impl)
    (hlen : ∀ a, a.length = s.blockLen → (hf s.iv a).length = s.chainLen)
    (A B₁ B₂ B₃ : Machine 1)
    (h1 : TopRed1 s secBits (PrefixFreePRF.paramsWord (nestParams s secBits')) hf A B₁)
    (h2 : TopRed2 s secBits (PrefixFreePRF.paramsWord (nestParams s secBits')) hf A B₂)
    (h3 : NmacRed (nmacBotParams s 0 secBitsN) (PrefixFreePRF.paramsWord (nestParams s secBits')) A B₃) :
    outputsOne (VarPRF.vlExp (PrefixFreePRF.paramsWord (nestParams s secBits')) (nestParams s secBits')
        (PrefixFreePRF.realFun (nestParams s secBits') impl) A) -
      outputsOne (VarPRF.vlExp (PrefixFreePRF.paramsWord (nestParams s secBits'))
        (nestParams s secBits') (PrefixFreePRF.idealFun (nestParams s secBits')) A) =
    (outputsOne (PRF.prfExp (topParams s secBits) (PRF.realFun (topParams s secBits) ht) B₁) -
      outputsOne (PRF.prfExp (topParams s secBits) (PRF.idealFun (topParams s secBits)) B₁)) +
    (outputsOne (PRF.prfExp (topParams s secBits) (PRF.realFun (topParams s secBits) ht) B₂) -
      outputsOne (PRF.prfExp (topParams s secBits) (PRF.idealFun (topParams s secBits)) B₂)) +
    (outputsOne (VarPRF.vlExp (PrefixFreePRF.paramsWord (nmacBotParams s 0 secBitsN))
        (nmacBotParams s 0 secBitsN) (PrefixFreePRF.realFun (nmacBotParams s 0 secBitsN) implN) B₃) -
      outputsOne (VarPRF.vlExp (PrefixFreePRF.paramsWord (nmacBotParams s 0 secBitsN))
        (nmacBotParams s 0 secBitsN) (PrefixFreePRF.idealFun (nmacBotParams s 0 secBitsN)) B₃)) := by
  set pw := PrefixFreePRF.paramsWord (nestParams s secBits')
  simp only [outputsOne_eq]
  rw [nest_real s pw hf A secBits' impl hI hlen, ideal_eq s _ rfl rfl rfl,
    top1_real s pw hf A secBits ht hT hlen B₁ h1, top1_ideal s pw hf A secBits B₁ h1,
    top2_real s pw hf A secBits ht hT hlen B₂ h2, top2_ideal s pw hf A secBits B₂ h2,
    nmac_real s pw hf A secBitsN implN hN B₃ h3, nmac_ideal s pw A secBitsN B₃ h3]
  ring

/-! ### Security in bits -/

/-- Three advantages, each of `λᵢ` bits against adversaries of cost at most `R · c`, give `λ` bits
against cost `c` when `2^{λ + 4} · R ≤ 2^{λᵢ}`. -/
theorem bits3 {lam c R l1 l2 l3 : ℕ} {a x1 x2 x3 : ℝ} (ha : a = x1 + x2 + x3)
    (h1 : (2 : ℝ) ^ l1 * x1 ^ 2 ≤ R * c) (h2 : (2 : ℝ) ^ l2 * x2 ^ 2 ≤ R * c)
    (h3 : (2 : ℝ) ^ l3 * x3 ^ 2 ≤ R * c)
    (p1 : 2 ^ (lam + 4) * R ≤ 2 ^ l1) (p2 : 2 ^ (lam + 4) * R ≤ 2 ^ l2)
    (p3 : 2 ^ (lam + 4) * R ≤ 2 ^ l3) :
    (2 : ℝ) ^ lam * a ^ 2 ≤ c := by
  set X : ℝ := 2 ^ lam
  have hX : 0 < X := by positivity
  have hc : (0 : ℝ) ≤ c := by positivity
  have key : ∀ (l : ℕ) (x : ℝ), (2 : ℝ) ^ l * x ^ 2 ≤ R * c → 2 ^ (lam + 4) * R ≤ 2 ^ l →
      16 * (X * x ^ 2) ≤ c := by
    intro l x hx hp
    have hp' : X * 16 * (R : ℝ) ≤ 2 ^ l := by
      have : ((2 ^ (lam + 4) * R : ℕ) : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast hp
      push_cast at this
      simp only [X]
      rw [pow_add] at this
      linarith
    rcases Nat.eq_zero_or_pos R with hR | hR
    · subst hR
      simp only [Nat.cast_zero, zero_mul] at hx
      have h2l : (0 : ℝ) < 2 ^ l := by positivity
      have : x ^ 2 ≤ 0 := by nlinarith [sq_nonneg x]
      have : x ^ 2 = 0 := le_antisymm this (sq_nonneg x)
      rw [this, mul_zero, mul_zero]; exact hc
    · have hR' : (0 : ℝ) < R := by exact_mod_cast hR
      have : X * 16 * (R : ℝ) * x ^ 2 ≤ (R : ℝ) * c := by
        calc X * 16 * (R : ℝ) * x ^ 2 ≤ 2 ^ l * x ^ 2 := by gcongr
          _ ≤ (R : ℝ) * c := hx
      nlinarith
  have k1 := key l1 x1 h1 p1
  have k2 := key l2 x2 h2 p2
  have k3 := key l3 x3 h3 p3
  have hsq : a ^ 2 ≤ 3 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
    rw [ha]; nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x2 - x3), sq_nonneg (x1 - x3)]
  calc X * a ^ 2 ≤ X * (3 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2)) := by gcongr
    _ = 3 * (X * x1 ^ 2 + X * x2 ^ 2 + X * x3 ^ 2) := by ring
    _ ≤ c := by linarith

/-- **The two-key nest is a secure PRF on `X^{≤ℓ}`** (Section 8.7.1), given the reductions: if
`htop` has `λ_t` bits, NMAC applied to `hbot` has `λ_N` bits, every adversary `A` has adversaries
`B₁, B₂, B₃` with the reduction laws and cost at most `R · cost A`, and
`2^{λ' + 4} R ≤ 2^{λ_t}`, `2^{λ' + 4} R ≤ 2^{λ_N}`, then the nest has `λ'` bits. -/
theorem nest_secure_of_reduction (secBits secBits' secBitsN R : ℕ)
    (hf : List Bool → List Bool → List Bool) (ht implN impl : Impl PRF.sig)
    (hT : IsTop s secBits hf ht)
    (hN : NMAC.IsNMAC (botParams s 0) s.maxBlocks secBitsN s.fpad hf implN)
    (hI : IsNest s secBits' hf impl)
    (hlen : ∀ a, a.length = s.blockLen → (hf s.iv a).length = s.chainLen)
    (hred : ∀ A : Machine 1, ∃ B₁ B₂ B₃ : Machine 1,
      TopRed1 s secBits (PrefixFreePRF.paramsWord (nestParams s secBits')) hf A B₁ ∧
      TopRed2 s secBits (PrefixFreePRF.paramsWord (nestParams s secBits')) hf A B₂ ∧
      NmacRed (nmacBotParams s 0 secBitsN) (PrefixFreePRF.paramsWord (nestParams s secBits')) A B₃ ∧
      B₁.cost ≤ R * A.cost ∧ B₂.cost ≤ R * A.cost ∧ B₃.cost ≤ R * A.cost)
    (hsecT : PRF.Secure (topParams s secBits) ht)
    (hsecN : VarPRF.Secure (nmacBotParams s 0 secBitsN) implN)
    (hpT : 2 ^ (secBits' + 4) * R ≤ 2 ^ secBits) (hpN : 2 ^ (secBits' + 4) * R ≤ 2 ^ secBitsN) :
    VarPRF.Secure (nestParams s secBits') impl := by
  intro A
  obtain ⟨B₁, B₂, B₃, h1, h2, h3, c1, c2, c3⟩ := hred A
  have e := nest_adv_eq s secBits secBits' secBitsN hf ht implN impl hT hN hI hlen A B₁ B₂ B₃ h1 h2 h3
  have s1 := hsecT B₁
  have s2 := hsecT B₂
  have s3 := hsecN B₃
  unfold IndistBits at s1 s2 s3 ⊢
  refine bits3 e (s1.trans ?_) (s2.trans ?_) (s3.trans ?_) hpT hpT hpN
  all_goals exact_mod_cast (by assumption : _ ≤ R * A.cost)

/-! ### HMAC -/

section HMACSec

variable (pw : List Bool) (hf : List Bool → List Bool → List Bool) (A : Machine 1)

theorem length_xorW (k p : List Bool) (hk : k.length = s.blockLen) (hp : p.length = s.blockLen) :
    (xorW k p).length = s.blockLen := by
  simp [xorW, List.length_zipWith, hk, hp]

theorem hmac_real (secBits' : ℕ) (impl : Impl PRF.sig) (hI : IsHMAC s secBits' hf impl)
    (hip : s.ipad.length = s.blockLen)
    (hlen : ∀ a, a.length = s.blockLen → (hf s.iv a).length = s.chainLen) :
    (VarPRF.vlExp pw (hmacParams s secBits') (PrefixFreePRF.realFun (hmacParams s secBits') impl)
      A).map Prod.fst = (uniformWord s.blockLen).bind fun k => keyGame s pw hf A (kdFun s hf k) := by
  unfold VarPRF.vlExp PrefixFreePRF.realFun
  rw [PMF.map_bind, PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have hk' : k.length = s.blockLen := BitString.length_of_mem_support_uniformList hk
  have hx := length_xorW s k s.ipad hk' hip
  simp only [Function.comp_apply]
  rw [VarPRF.vlOracle_congr _
    (g' := fun xs => PMF.pure (NMAC.nmacFun hf s.chainLen s.fpad (kdFun s hf k) xs))
    fun xs hxs => by rw [hI k xs hk' hxs, hmacFun_eq s hf k hx (hlen _ hx)], keyGame,
    vlOracle_params (p := hmacParams s secBits') (p' := inParams s) rfl rfl]

theorem kd_real (secBits : ℕ) (g : Impl PRG.sig) (hK : IsKD s secBits hf g)
    (hip : s.ipad.length = s.blockLen) (hop : s.opad.length = s.blockLen)
    (hlen : ∀ a, a.length = s.blockLen → (hf s.iv a).length = s.chainLen) (B : Machine)
    (hB : KdRed s secBits pw hf A B) :
    (PRG.realInstance (kdParams s secBits) g).bind B.run =
      (uniformWord s.blockLen).bind fun k => keyGame s pw hf A (kdFun s hf k) := by
  unfold PRG.realInstance
  rw [PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have hk' : k.length = s.blockLen := BitString.length_of_mem_support_uniformList hk
  have hl : (kdFun s hf k).length = s.chainLen + s.chainLen := by
    simp [kdFun, hlen _ (length_xorW s k _ hk' hip), hlen _ (length_xorW s k _ hk' hop)]
  rw [show (kdParams s secBits).seedLen = s.blockLen from rfl] at hk
  rw [hK k hk', PMF.pure_map, PMF.pure_bind, hB _ hl]

theorem kd_ideal (secBits : ℕ) (B : Machine) (hB : KdRed s secBits pw hf A B) :
    (PRG.idealInstance (kdParams s secBits)).bind B.run = hyb2 s pw hf A := by
  unfold PRG.idealInstance hyb2
  rw [PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  exact hB r (BitString.length_of_mem_support_uniformList hr)

end HMACSec

/-- **The hybrid argument for HMAC**: `PRFadv[A, HMAC] = PRGadv[B, kdFun] + PRFadv[B₃, NMAC_hbot]`
(signed). -/
theorem hmac_adv_eq (secBits secBits' secBitsN : ℕ) (hf : List Bool → List Bool → List Bool)
    (g : Impl PRG.sig) (implN impl : Impl PRF.sig) (hK : IsKD s secBits hf g)
    (hN : NMAC.IsNMAC (botParams s 0) s.maxBlocks secBitsN s.fpad hf implN)
    (hI : IsHMAC s secBits' hf impl)
    (hip : s.ipad.length = s.blockLen) (hop : s.opad.length = s.blockLen)
    (hlen : ∀ a, a.length = s.blockLen → (hf s.iv a).length = s.chainLen)
    (A : Machine 1) (B : Machine) (B₃ : Machine 1)
    (h1 : KdRed s secBits (PrefixFreePRF.paramsWord (hmacParams s secBits')) hf A B)
    (h3 : NmacRed (nmacBotParams s 0 secBitsN) (PrefixFreePRF.paramsWord (hmacParams s secBits')) A B₃) :
    outputsOne (VarPRF.vlExp (PrefixFreePRF.paramsWord (hmacParams s secBits')) (hmacParams s secBits')
        (PrefixFreePRF.realFun (hmacParams s secBits') impl) A) -
      outputsOne (VarPRF.vlExp (PrefixFreePRF.paramsWord (hmacParams s secBits'))
        (hmacParams s secBits') (PrefixFreePRF.idealFun (hmacParams s secBits')) A) =
    (B.acceptProb (PRG.realInstance (kdParams s secBits) g) -
      B.acceptProb (PRG.idealInstance (kdParams s secBits))) +
    (outputsOne (VarPRF.vlExp (PrefixFreePRF.paramsWord (nmacBotParams s 0 secBitsN))
        (nmacBotParams s 0 secBitsN) (PrefixFreePRF.realFun (nmacBotParams s 0 secBitsN) implN) B₃) -
      outputsOne (VarPRF.vlExp (PrefixFreePRF.paramsWord (nmacBotParams s 0 secBitsN))
        (nmacBotParams s 0 secBitsN) (PrefixFreePRF.idealFun (nmacBotParams s 0 secBitsN)) B₃)) := by
  set pw := PrefixFreePRF.paramsWord (hmacParams s secBits')
  simp only [outputsOne_eq, Machine.acceptProb]
  rw [hmac_real s pw hf A secBits' impl hI hip hlen, ideal_eq s _ rfl rfl rfl,
    kd_real s pw hf A secBits g hK hip hop hlen B h1, kd_ideal s pw hf A secBits B h1,
    nmac_real s pw hf A secBitsN implN hN B₃ h3, nmac_ideal s pw A secBitsN B₃ h3]
  ring

/-- **HMAC is a secure PRF on `X^{≤ℓ}`** (Section 8.7.2), given the reductions: if the key
derivation `kdFun` is a PRG with `λ_g` bits, NMAC applied to `hbot` has `λ_N` bits, every
adversary `A` has adversaries `B, B₃` with the reduction laws and cost at most `R · cost A`, and
`2^{λ' + 4} R ≤ 2^{λ_g}`, `2^{λ' + 4} R ≤ 2^{λ_N}`, then HMAC has `λ'` bits. -/
theorem hmac_secure_of_reduction (secBits secBits' secBitsN R : ℕ)
    (hf : List Bool → List Bool → List Bool) (g : Impl PRG.sig) (implN impl : Impl PRF.sig)
    (hK : IsKD s secBits hf g)
    (hN : NMAC.IsNMAC (botParams s 0) s.maxBlocks secBitsN s.fpad hf implN)
    (hI : IsHMAC s secBits' hf impl)
    (hip : s.ipad.length = s.blockLen) (hop : s.opad.length = s.blockLen)
    (hlen : ∀ a, a.length = s.blockLen → (hf s.iv a).length = s.chainLen)
    (hred : ∀ A : Machine 1, ∃ (B : Machine) (B₃ : Machine 1),
      KdRed s secBits (PrefixFreePRF.paramsWord (hmacParams s secBits')) hf A B ∧
      NmacRed (nmacBotParams s 0 secBitsN) (PrefixFreePRF.paramsWord (hmacParams s secBits')) A B₃ ∧
      B.cost ≤ R * A.cost ∧ B₃.cost ≤ R * A.cost)
    (hsecK : PRG.Secure (kdParams s secBits) g)
    (hsecN : VarPRF.Secure (nmacBotParams s 0 secBitsN) implN)
    (hpK : 2 ^ (secBits' + 4) * R ≤ 2 ^ secBits) (hpN : 2 ^ (secBits' + 4) * R ≤ 2 ^ secBitsN) :
    VarPRF.Secure (hmacParams s secBits') impl := by
  intro A
  obtain ⟨B, B₃, h1, h3, c1, c3⟩ := hred A
  have e := hmac_adv_eq s secBits secBits' secBitsN hf g implN impl hK hN hI hip hop hlen A B B₃ h1 h3
  have s1 := hsecK B
  have s3 := hsecN B₃
  unfold IndistBits at s1 s3 ⊢
  have z : (2 : ℝ) ^ secBits * (0 : ℝ) ^ 2 ≤ R * A.cost := by
    rw [zero_pow two_ne_zero, mul_zero]; positivity
  refine bits3 (x2 := 0) (by rw [e]; ring) (s1.trans ?_) z (s3.trans ?_) hpK hpK hpN
  all_goals exact_mod_cast (by assumption : _ ≤ R * A.cost)

end Foundations.HMAC
