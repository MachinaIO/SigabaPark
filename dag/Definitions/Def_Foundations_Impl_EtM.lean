import Definitions.Def_Foundations_AE
import Definitions.Def_Foundations_MAC
import Definitions.Def_Foundations_InlineRelay
import SigabaNeoStd.Machines.Compose.AndThen
import SigabaNeoStd.Machines.Prog.FrameIO
import CslibFrontier.Probability.PMF.Bind

/-!
# Encrypt-then-MAC: Theorem 9.2

Boneh–Shoup (v0.6), Section 9.4.1 (pp. 367–368): for a cipher `E = (E, D)` over `(K_e, M, C)` and
a MAC system `I = (S, V)` over `(K_m, C, T)`, the encrypt-then-MAC system
`E_EtM = (E_EtM, D_EtM)` over `(K_e × K_m, M, C × T)` is

  `E_EtM((k_e, k_m), m) := c ←R E(k_e, m), t ←R S(k_m, c), output (c, t)`,
  `D_EtM((k_e, k_m), (c, t)) := reject if V(k_m, c, t) = reject, otherwise D(k_e, c)`.

Theorem 9.2 (p. 367): `E_EtM` is AE secure if `E` is CPA secure and `I` is a secure MAC. In
particular, for every CI adversary `A_ci` there is a MAC adversary `B_mac`, an elementary wrapper
making no more signing queries than `A_ci` makes encryption queries, with
`CIadv[A_ci, E_EtM] = MACadv[B_mac, I]`, and for every CPA adversary `A_cpa` there is a CPA
adversary `B_cpa` of `E`, an elementary wrapper, with `CPAadv[A_cpa, E_EtM] = CPAadv[B_cpa, E]`.
(The book's MAC security, Definition 6.2, is the strong one: the forgery `(m, t)` must only be a
new *pair*; the remark after the proof explains why EtM needs it. `Foundations.MAC.Secure` is that
notion.)

This file proves the theorem for the primitives `Foundations.CPACipher`
(`Def_Foundations_CPACipher`), `Foundations.MAC` (`Def_Foundations_MAC`) and
`Foundations.AECipher` (`Def_Foundations_AE`), for **any** AE implementation whose algorithms have
the laws of `E_EtM` built from implementations `e` of the cipher and `mac` of the MAC
(`IsEtMImpl`), and **any** reduction machines with the laws of the book's `B_mac` and `B_cpa`
(`CIReductionLaw`, `CPAReductionLaw`), with explicit cost factors.

**Parameters.** `params λ pE pM`: AE keys of `pE.keyLen + pM.keyLen` bits, messages those of the
cipher (`pE.msgLens`). The AE key `k ←R {0,1}^{ℓ_e + ℓ_m}` is split as `k = k_e ++ k_m` with
`|k_e| = ℓ_e`, `|k_m| = ℓ_m`; a uniform `k` is a uniform `k_e` followed by an independent uniform
`k_m` (`BitString.uniformList_add`), which is the book's `(k_e, k_m) ←R K_e × K_m`.

**Ciphertexts.** The pair `(c, t)` is the word `encodeTuple [c, t]`. `D_EtM` rejects (verdict
`[false]`) every word that is not such a pair, a pair whose `c` is not a message of the MAC (the
MAC is defined over `(K_m, C, T)`: `C` must be in its message space, `CtIsMsg`), and a pair whose
tag is longer than `tagCap mac`, the clock of the machine of `S` (no tag of `S` is longer:
`tagLe`). The last check is what lets a machine with a bounded clock decide whether its input is
exactly a pair; it can only make `D_EtM` reject more, so it costs nothing in the proofs.

**Main results.**

* `correct_of_isEtMImpl`: if `E` and `I` are correct and the ciphertexts of `E` are messages of
  `I` (`CtIsMsg`), `E_EtM` is correct.
* **Ciphertext integrity.** `ciRun_eq`: the CI challenger of `E_EtM` with the key `k_e ++ k_m`,
  whose state is the list of ciphertexts given out, is the emulated challenger of `B_mac`
  (`ciEmu`: `c ←R E(k_e, m)`, then a signing query `c` to the MAC challenger), whose state is the
  MAC challenger's list of signed pairs, under the state map `ctsOf` (`runWith_stateMap`).
  `ciWin_le`: a winning `E_EtM` forgery `w` is `encodeTuple [c, t]` with `(c, t)` not a signed pair
  and `V(k_m, c, t) = accept`, a winning MAC forgery. `ciAdv_le`: **`CIadv[A, E_EtM] ≤
  MACadv[B, I]`** for a `B` with the reduction law (the book's equality up to the tag-length cap).
  `ciSecure_of_reduction`: if `I` is secure with `λ_m` bits and every `A` has such a `B` with
  `cost B ≤ R · cost A`, `E_EtM` has ciphertext integrity with `λ` bits as soon as
  `2^λ · R ≤ 2^λ_m`.
* **CPA security.** `cpaOracle_eq`: the CPA challenger of `E_EtM` with the key `k_e ++ k_m` is the
  emulated challenger of `B_cpa` (`cpaEmu`: relay `(m₀, m₁)` to the CPA challenger of `E`, then
  tag its answer with `S(k_m, ·)`). `cpaExp_eq`: **`CPAadv[A, E_EtM] = CPAadv[B, E]`** (in fact the
  two experiments have the same law for each `b`). `cpaSecure_of_reduction`: if `E` is CPA secure
  with `λ_e` bits and every `A` has such a `B` with `cost B ≤ R · cost A`, `E_EtM` is CPA secure
  with `λ` bits as soon as `2^λ · R ≤ 2^λ_e`.
* `secure_of_reductions`: the three propositions of `Foundations.AECipher` together.

**Modelling choices.**

* `IsEtMImpl` states the laws of `E_EtM` and `D_EtM` on split keys `k_e ++ k_m` (`E_EtM` on
  messages, `D_EtM` on every word). It is the interface to explicit machines built from the
  machines of `e` and `mac` (the open theorem node `Foundations.EtM.impl_exists`).
* The reductions are interfaces with a cost factor (`CIReductionLaw`, `CPAReductionLaw`), as in
  `StreamCipher.semanticallySecure_of_reduction` and `PRFMAC.secure_of_reduction`. They keep
  oracle channels: `B_mac` draws `k_e` and answers `A`'s query `m` with `(c, t)`,
  `c ←R E(k_e, m)` and `t` the answer of its own MAC challenger to `c`; `B_cpa` draws `k_m`,
  relays `A`'s query `(m₀, m₁)` to its own CPA challenger and answers `(c, S(k_m, c))`
  (malformed queries, recognised by `B_cpa` itself, are answered with the empty word, as by the
  challenger of `E_EtM`). Their handlers transform queries and run the machines of `E` or `S`, so
  the machines need the forwarding-inlining kit (`Foundations.Relay.inlineForward_exists`); their
  existence is the open theorem nodes `Foundations.EtM.ciReduction_exists` and
  `Foundations.EtM.cpaReduction_exists`.
* The laws of the reductions are stated against the challengers they face in the proofs (the
  signing oracle of `mac` under every key of `ℓ_m` bits; the CPA challenger of `e` under every key
  of `ℓ_e` bits and every `b`).
* The book's second statement (1AE security from semantic security and a one-time MAC) is not
  formalized here.
-/

namespace Foundations

open SigabaNeo Cslib
open scoped ENNReal

namespace EtM

/-! ### Generic facts -/

/-- A law whose support is inside `{a}` gives `a` probability `1`. -/
theorem apply_eq_one_of_support {α : Type} (μ : PMF α) (a : α) (h : ∀ x ∈ μ.support, x = a) :
    μ a = 1 := by
  rw [PMF.apply_eq_one_iff]
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · exact h x
  · rintro rfl
    obtain ⟨y, hy⟩ := μ.support_nonempty
    rwa [h y hy] at hy

/-- A law giving `a` probability `1` has support `{a}`. -/
theorem eq_of_apply_eq_one {α : Type} {μ : PMF α} {a : α} (h : μ a = 1) :
    ∀ x ∈ μ.support, x = a := by
  rw [PMF.apply_eq_one_iff] at h
  intro x hx
  rw [h] at hx
  exact hx

/-- Monotonicity of `bind` at a point. -/
theorem bind_apply_le {α β : Type} (μ : PMF α) (f g : α → PMF β) (b : β)
    (h : ∀ a ∈ μ.support, f a b ≤ g a b) : μ.bind f b ≤ μ.bind g b := by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · gcongr
    exact h a ha
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, zero_mul, zero_mul]

/-- The probability of `true`. -/
theorem prob_true (μ : PMF Bool) : prob μ (fun b => b = true) = (μ true).toReal := by
  unfold prob
  have hset : {b : Bool | b = true} = {true} := rfl
  rw [hset, PMF.toOuterMeasure_apply_singleton]

/-- A word decoded as a tuple is the encoding of that tuple. -/
theorem decodeArgs_some {n : ℕ} {w : List Bool} {xs : List (List Bool)}
    (h : decodeArgs n w = some xs) : xs.length = n ∧ encodeTuple xs = w := by
  unfold decodeArgs at h
  split_ifs at h with hw
  obtain rfl := Option.some.inj h
  exact Classical.choose_spec hw

/-- The pair `(c, t)` decodes as itself. -/
theorem decodeArgs_pair (c t : List Bool) : decodeArgs 2 (encodeTuple [c, t]) = some [c, t] :=
  CPACipher.decodeArgs_encodeTuple [c, t]

/-- The first decoded output of a machine is no longer than its output word. -/
theorem length_decode_le (w : List Bool) : ((decodeTuple 1 w).getD 0 []).length ≤ w.length := by
  unfold decodeTuple
  split_ifs with h
  · obtain ⟨hl, he⟩ := Classical.choose_spec h
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
    rw [ha] at he ⊢
    rw [← he, Tape.Prog.encodeTuple_single, Tape.Prog.length_frame]
    simp only [List.getD_cons_zero]
    omega
  · simp

/-- A machine writes at most one output bit per step. -/
theorem length_run_le (M : Machine) (x w : List Bool) (hw : w ∈ (M.run x).support) :
    w.length ≤ M.time := by
  rw [Machine.run_eq_law, PMF.mem_support_map_iff] at hw
  obtain ⟨c, hc, rfl⟩ := hw
  have := Compose.length_output_of_mem_law M.machine M.time _ c hc
  simpa [Turing.MultiTapeMachine.initialConfig] using this

/-! ### The encrypt-then-MAC system -/

/-- The parameters of `E_EtM` at `λ` bits: keys of `ℓ_e + ℓ_m` bits, the cipher's messages. -/
def params (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) : Cipher.Params :=
  { secBits := secBits, keyLen := pE.keyLen + pM.keyLen, msgLens := pE.msgLens }

theorem isMsg_params {secBits : ℕ} {pE : Cipher.Params} {pM : MAC.Params} {m : List Bool} :
    Cipher.IsMsg (params secBits pE pM) m ↔ Cipher.IsMsg pE m := Iff.rfl

/-- The longest tag `D_EtM` accepts: the clock of the machine of `S`. -/
def tagCap (mac : Impl MAC.sig) : ℕ := (mac.machine MAC.Alg.sign).time

/-- **No tag is longer than `tagCap mac`.** -/
theorem tagLe (pM : MAC.Params) (mac : Impl MAC.sig) (k c t : List Bool)
    (ht : t ∈ (MAC.sign pM mac k c).support) : t.length ≤ tagCap mac := by
  have hlen : (MAC.sig MAC.Alg.sign).outputs.length = 1 := rfl
  simp only [MAC.sign, out1, Impl.run, PMF.map_comp, PMF.mem_support_map_iff, hlen] at ht
  obtain ⟨w, hw, rfl⟩ := ht
  exact (length_decode_le w).trans (length_run_le _ _ _ hw)

section Laws

variable (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig) (mac : Impl MAC.sig)

/-- **The law of `E_EtM((k_e, k_m), m)`**: `c ←R E(k_e, m)`, `t ←R S(k_m, c)`, the word
`encodeTuple [c, t]`. -/
noncomputable def encLaw (ke km m : List Bool) : PMF (List Bool) :=
  (Cipher.enc pE e ke m).bind fun c => (MAC.sign pM mac km c).map fun t => encodeTuple [c, t]

/-- **The law of `D_EtM((k_e, k_m), w)`**: for `w = encodeTuple [c, t]` with `c` a message of the
MAC and `|t| ≤ tagCap mac`, accept with `D(k_e, c)` if `V(k_m, c, t) = accept`; reject otherwise. -/
noncomputable def decLaw (ke km w : List Bool) : PMF (List Bool × List Bool) :=
  match decodeArgs 2 w with
  | some [c, t] =>
    if MAC.IsMsg pM c ∧ t.length ≤ tagCap mac then
      (MAC.accepts pM mac km c t).bind fun acc =>
        if acc then (Cipher.dec pE e ke c).map fun m => ([true], m) else PMF.pure ([false], [])
    else PMF.pure ([false], [])
  | _ => PMF.pure ([false], [])

/-- The ciphertexts of `E` are messages of the MAC (`I` is defined over `(K_m, C, T)`). -/
def CtIsMsg : Prop :=
  ∀ k m : List Bool, k.length = pE.keyLen → Cipher.IsMsg pE m →
    ∀ c ∈ (Cipher.enc pE e k m).support, MAC.IsMsg pM c

end Laws

/-- **The laws of `E_EtM`.** On every split key `k_e ++ k_m` (`|k_e| = ℓ_e`, `|k_m| = ℓ_m`),
`E(k_e ++ k_m, m)` has the law `encLaw` on every message, and `D(k_e ++ k_m, w)` the law `decLaw`
on every word. -/
def IsEtMImpl (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
    (mac : Impl MAC.sig) (impl : Impl AE.sig) : Prop :=
  ∀ ke km : List Bool, ke.length = pE.keyLen → km.length = pM.keyLen →
    (∀ m, Cipher.IsMsg pE m →
      AE.enc (params secBits pE pM) impl (ke ++ km) m = encLaw pE pM e mac ke km m) ∧
    ∀ w, AE.dec (params secBits pE pM) impl (ke ++ km) w = decLaw pE pM e mac ke km w

variable {secBits : ℕ} {pE : Cipher.Params} {pM : MAC.Params} {e : Impl Cipher.sig}
  {mac : Impl MAC.sig} {impl : Impl AE.sig}

/-- Every key of `ℓ_e + ℓ_m` bits is a split key. -/
theorem split_key (k : List Bool) (hk : k.length = pE.keyLen + pM.keyLen) :
    (k.take pE.keyLen).length = pE.keyLen ∧ (k.drop pE.keyLen).length = pM.keyLen ∧
      k = k.take pE.keyLen ++ k.drop pE.keyLen := by
  refine ⟨?_, ?_, (List.take_append_drop _ _).symm⟩
  · rw [List.length_take, hk]; omega
  · rw [List.length_drop, hk]; omega

/-! ### Correctness -/

/-- **Correctness of `E_EtM`**: if `E` and `I` are correct and the ciphertexts of `E` are messages
of `I`, then `D_EtM((k_e, k_m), E_EtM((k_e, k_m), m))` accepts with `m` with probability `1`. -/
theorem correct_of_isEtMImpl (h : IsEtMImpl secBits pE pM e mac impl) (hct : CtIsMsg pE pM e)
    (hE : Cipher.Correct pE e) (hM : MAC.Correct pM mac) :
    AE.Correct (params secBits pE pM) impl := by
  intro k m hk hm
  obtain ⟨hke, hkm, hsplit⟩ := split_key k hk
  set ke := k.take pE.keyLen
  set km := k.drop pE.keyLen
  have hm' : Cipher.IsMsg pE m := hm
  unfold AE.decryptLaw
  rw [hsplit, (h ke km hke hkm).1 m hm']
  apply apply_eq_one_of_support
  intro x hx
  rw [PMF.mem_support_bind_iff] at hx
  obtain ⟨w, hw, hx⟩ := hx
  rw [(h ke km hke hkm).2 w] at hx
  unfold encLaw at hw
  rw [PMF.mem_support_bind_iff] at hw
  obtain ⟨c, hc, hw⟩ := hw
  rw [PMF.mem_support_map_iff] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  unfold decLaw at hx
  rw [decodeArgs_pair] at hx
  have hcm : MAC.IsMsg pM c := hct ke m hke hm' c hc
  have htl : t.length ≤ tagCap mac := tagLe pM mac km c t ht
  simp only [if_pos (And.intro hcm htl)] at hx
  rw [PMF.mem_support_bind_iff] at hx
  obtain ⟨acc, hacc, hx⟩ := hx
  have hacc' : acc = true := eq_of_apply_eq_one (hM km c hkm hcm) acc
    ((PMF.mem_support_bind_iff _ _ _).mpr ⟨t, ht, hacc⟩)
  subst hacc'
  simp only [if_true] at hx
  rw [PMF.mem_support_map_iff] at hx
  obtain ⟨m', hm'', rfl⟩ := hx
  have := eq_of_apply_eq_one (hE ke m hke hm') m'
    ((PMF.mem_support_bind_iff _ _ _).mpr ⟨c, hc, hm''⟩)
  rw [this]

/-! ### Ciphertext integrity (Attack Game 9.1 from Attack Game 6.1) -/

/-- **The challenger emulated by `B_mac`** for the encryption law `encK = E(k_e, ·)` and its own
MAC challenger `O`: a message `m` is answered with `(c, t)`, `c ←R E(k_e, m)` and `t` the answer of
`O` to the signing query `c`; other queries with the empty word. The state is `O`'s. -/
noncomputable def ciEmu {τ : Type} (p : Cipher.Params) (encK : List Bool → PMF (List Bool))
    (O : Fin 1 × List Bool → StateT τ PMF (List Bool)) :
    Fin 1 × List Bool → StateT τ PMF (List Bool) := fun q s =>
  if Cipher.IsMsg p q.2 then
    (encK q.2).bind fun c => (O (0, c) s).map fun r => (encodeTuple [c, r.1], r.2)
  else PMF.pure ([], s)

/-- **The law of the MAC adversary `B_mac` of `A`** (proof of Theorem 9.2): against the signing
oracle of `mac` with any key of `ℓ_m` bits, `B_mac` run on the MAC parameters outputs, jointly with
the final list of signed pairs, what `A` outputs against the emulated challenger `ciEmu` with
`k_e ←R {0,1}^{ℓ_e}`: `A`'s candidate ciphertext `(c, t)` is `B_mac`'s candidate forgery. -/
def CIReductionLaw (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
    (mac : Impl MAC.sig) (A B : Machine 1) : Prop :=
  ∀ km : List Bool, km.length = pM.keyLen →
    B.runWith (MAC.signOracle pM mac km) (MAC.paramsWord pM) [] =
      (uniformWord pE.keyLen).bind fun ke =>
        A.runWith (ciEmu (params secBits pE pM) (Cipher.enc pE e ke) (MAC.signOracle pM mac km))
          (Cipher.paramsWord (params secBits pE pM)) []

/-- The ciphertexts given out, from the signed pairs: `(c_i, t_i)` as words, latest first. -/
def ctsOf (signed : List (List Bool × List Bool)) : List (List Bool) :=
  (signed.map fun x => encodeTuple [x.1, x.2]).reverse

theorem ctsOf_snoc (signed : List (List Bool × List Bool)) (c t : List Bool) :
    ctsOf (signed ++ [(c, t)]) = encodeTuple [c, t] :: ctsOf signed := by
  simp [ctsOf]

theorem mem_ctsOf (signed : List (List Bool × List Bool)) (c t : List Bool) :
    encodeTuple [c, t] ∈ ctsOf signed ↔ (c, t) ∈ signed := by
  unfold ctsOf
  rw [List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨x, hx, he⟩
    have := encodeTuple_injective he
    simp only [List.cons.injEq, and_true] at this
    rw [← this.1, ← this.2]
    exact hx
  · intro h
    exact ⟨(c, t), h, rfl⟩

/-- **The CI challenger of `E_EtM` is the emulated challenger**, the list of ciphertexts given out
being `ctsOf` of the list of signed pairs. -/
theorem ciOracle_eq (h : IsEtMImpl secBits pE pM e mac impl) (hct : CtIsMsg pE pM e)
    (ke km : List Bool) (hke : ke.length = pE.keyLen) (hkm : km.length = pM.keyLen)
    (q : Fin 1 × List Bool) (s : List (List Bool × List Bool)) :
    AE.ciOracle (params secBits pE pM) impl (ke ++ km) q (ctsOf s) =
      (ciEmu (params secBits pE pM) (Cipher.enc pE e ke) (MAC.signOracle pM mac km) q s).map
        fun r => (r.1, ctsOf r.2) := by
  unfold AE.ciOracle ciEmu
  by_cases hq : Cipher.IsMsg (params secBits pE pM) q.2
  · rw [if_pos hq, if_pos hq, (h ke km hke hkm).1 q.2 hq, encLaw, PMF.map_bind, PMF.map_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_
    have hcm : MAC.IsMsg pM c := hct ke q.2 hke hq c hc
    unfold MAC.signOracle
    simp only [if_pos hcm, PMF.map_comp]
    congr 1
    funext t
    simp [ctsOf_snoc]
  · rw [if_neg hq, if_neg hq, PMF.pure_map]

/-- **Game 0 of the CI proof**: `A` against the CI challenger of `E_EtM` with the key `k_e ++ k_m`
is `A` against the emulated challenger, the state mapped by `ctsOf`. -/
theorem ciRun_eq (h : IsEtMImpl secBits pE pM e mac impl) (hct : CtIsMsg pE pM e)
    (ke km : List Bool) (hke : ke.length = pE.keyLen) (hkm : km.length = pM.keyLen)
    (A : Machine 1) :
    A.runWith (AE.ciOracle (params secBits pE pM) impl (ke ++ km))
        (Cipher.paramsWord (params secBits pE pM)) [] =
      (A.runWith (ciEmu (params secBits pE pM) (Cipher.enc pE e ke) (MAC.signOracle pM mac km))
        (Cipher.paramsWord (params secBits pE pM)) []).map fun r => (r.1, ctsOf r.2) :=
  Relay.runWith_stateMap _ _ ctsOf (fun q s => ciOracle_eq h hct ke km hke hkm q s) _ []

/-- The acceptance decision of `D_EtM` on a pair that passed the checks is `V`'s. -/
theorem map_accepts_dec (ke km c t : List Bool) :
    ((MAC.accepts pM mac km c t).bind fun acc =>
        if acc then (Cipher.dec pE e ke c).map (fun m => ([true], m))
        else PMF.pure (([false] : List Bool), ([] : List Bool))).map
      (fun d => decide (AE.Accepts d)) = MAC.accepts pM mac km c t := by
  rw [PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (MAC.accepts pM mac km c t)]
  congr 1
  funext acc
  cases acc
  · simp [AE.Accepts]
  · simp only [if_true, PMF.map_comp]
    have : ((fun d : List Bool × List Bool => decide (AE.Accepts d)) ∘
        fun m : List Bool => (([true] : List Bool), m)) = Function.const _ true := by
      funext m
      simp [AE.Accepts]
    rw [this, PMF.map_const]

/-- **A winning `E_EtM` forgery is a winning MAC forgery**: the probability that `w` wins the CI
game (given out the ciphertexts `ctsOf signed`) is at most the probability that it wins the MAC
game (given the signed pairs `signed`). -/
theorem ciWin_le (h : IsEtMImpl secBits pE pM e mac impl) (ke km : List Bool)
    (hke : ke.length = pE.keyLen) (hkm : km.length = pM.keyLen)
    (signed : List (List Bool × List Bool)) (w : List Bool) :
    (if w ∈ ctsOf signed then PMF.pure false
      else (AE.dec (params secBits pE pM) impl (ke ++ km) w).map fun d => decide (AE.Accepts d))
        true ≤ MAC.forgeryWins pM mac km signed w true := by
  rw [(h ke km hke hkm).2 w]
  unfold decLaw MAC.forgeryWins
  rcases hw : decodeArgs 2 w with _ | ⟨_ | ⟨c, _ | ⟨t, _ | ⟨_, _⟩⟩⟩⟩
  all_goals try (split_ifs <;> simp [AE.Accepts]; done)
  have hwe : w = encodeTuple [c, t] := (decodeArgs_some hw).2.symm
  by_cases hmem : (c, t) ∈ signed
  · rw [if_pos (by rw [hwe]; exact (mem_ctsOf signed c t).mpr hmem)]
    simp
  · rw [if_neg (by rw [hwe]; exact fun h' => hmem ((mem_ctsOf signed c t).mp h'))]
    dsimp only
    by_cases hc : MAC.IsMsg pM c ∧ t.length ≤ tagCap mac
    · rw [if_pos hc, if_pos ⟨hc.1, hmem⟩, map_accepts_dec]
    · rw [if_neg hc, PMF.pure_map]
      simp [AE.Accepts]

/-- Winning with an accepted message of `M` is at most winning with any accepted output. -/
theorem map_acceptsMsg_le (p : Cipher.Params) (μ : PMF (List Bool × List Bool)) :
    (μ.map fun d => decide (AE.AcceptsMsg p d)) true ≤
      (μ.map fun d => decide (AE.Accepts d)) true := by
  simp only [PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun d => ?_
  by_cases h : AE.AcceptsMsg p d
  · simp [h, h.1]
  · simp [h]

/-- **`CIadv[A, E_EtM] ≤ MACadv[B, I]`** (as probabilities of the events, in `ℝ≥0∞`), for a MAC
adversary `B` with the reduction law. -/
theorem ciExp_le (h : IsEtMImpl secBits pE pM e mac impl) (hct : CtIsMsg pE pM e) (A B : Machine 1)
    (hB : CIReductionLaw secBits pE pM e mac A B) :
    AE.ciExp (params secBits pE pM) impl A true ≤ MAC.forgeExp pM mac B true := by
  unfold AE.ciExp MAC.forgeExp
  show ((BitString.uniformList (pE.keyLen + pM.keyLen)).bind _) true ≤ _
  rw [BitString.uniformList_add, PMF.bind_bind]
  simp only [PMF.bind_map]
  rw [PMF.bind_comm]
  refine bind_apply_le _ _ _ _ fun km hkm => ?_
  have hkm' := BitString.length_of_mem_support_uniformList hkm
  rw [hB km hkm', PMF.bind_bind]
  refine bind_apply_le _ _ _ _ fun ke hke => ?_
  have hke' := BitString.length_of_mem_support_uniformList hke
  show (A.runWith (AE.ciOracle (params secBits pE pM) impl (ke ++ km))
      (Cipher.paramsWord (params secBits pE pM)) []).bind _ true ≤ _
  rw [ciRun_eq h hct ke km hke' hkm' A, PMF.bind_map]
  refine bind_apply_le _ _ _ _ fun r _ => ?_
  refine le_trans ?_ (ciWin_le h ke km hke' hkm' r.2 r.1)
  simp only [Function.comp]
  split_ifs
  · exact le_rfl
  · exact map_acceptsMsg_le _ _

/-- `CIadv[A, E_EtM] ≤ MACadv[B, I]` as real probabilities. -/
theorem ciAdv_le (h : IsEtMImpl secBits pE pM e mac impl) (hct : CtIsMsg pE pM e) (A B : Machine 1)
    (hB : CIReductionLaw secBits pE pM e mac A B) :
    prob (AE.ciExp (params secBits pE pM) impl A) (fun w => w = true) ≤
      prob (MAC.forgeExp pM mac B) (fun b => b = true) := by
  rw [prob_true, prob_true]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (ciExp_le h hct A B hB)

/-- **Ciphertext integrity of `E_EtM`, given the reduction.** If `I` is a secure MAC with `λ_m`
bits, the ciphertexts of `E` are messages of `I`, and every CI adversary `A` has a MAC adversary
`B` with the reduction law and `cost B ≤ R · cost A`, then `E_EtM` has ciphertext integrity with
`λ` bits as soon as `2^λ · R ≤ 2^λ_m`. -/
theorem ciSecure_of_reduction (h : IsEtMImpl secBits pE pM e mac impl) (hct : CtIsMsg pE pM e)
    (hSec : MAC.Secure pM mac) (R : ℕ) (hR : 2 ^ secBits * R ≤ 2 ^ pM.secBits)
    (hred : ∀ A : Machine 1, ∃ B : Machine 1, CIReductionLaw secBits pE pM e mac A B ∧
      B.cost ≤ R * A.cost) :
    AE.CISecure (params secBits pE pM) impl := by
  intro A
  obtain ⟨B, hB, hc⟩ := hred A
  have hle := ciAdv_le h hct A B hB
  have hM := hSec B
  unfold WinBits at hM ⊢
  set P := prob (AE.ciExp (params secBits pE pM) impl A) (fun w => w = true)
  set Q := prob (MAC.forgeExp pM mac B) (fun b => b = true)
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hRpos : (0 : ℝ) < R := by
    have h1 : 1 ≤ B.cost := Machine.one_le_cost _
    have : 0 < R * A.cost := by omega
    exact_mod_cast Nat.pos_of_mul_pos_right this
  have hR' : (2 : ℝ) ^ secBits * R ≤ 2 ^ pM.secBits := by exact_mod_cast hR
  have key : (2 : ℝ) ^ secBits * P * R ≤ (A.cost : ℝ) * R := by
    calc (2 : ℝ) ^ secBits * P * R = (2 ^ secBits * R) * P := by ring
      _ ≤ 2 ^ pM.secBits * P := mul_le_mul_of_nonneg_right hR' hP0
      _ ≤ 2 ^ pM.secBits * Q := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ B.cost := hM
      _ ≤ R * A.cost := by exact_mod_cast hc
      _ = (A.cost : ℝ) * R := by ring
  exact le_of_mul_le_mul_right key hRpos

/-! ### CPA security (Attack Game 5.2 from Attack Game 5.2) -/

/-- **The challenger emulated by `B_cpa`** with the tagging law `sgnK = S(k_m, ·)` and its own CPA
challenger `O`: a well-formed query `(m₀, m₁)` is relayed to `O`, and its answer `c` is answered
as `(c, t)`, `t ←R S(k_m, c)`; malformed queries are answered with the empty word. -/
noncomputable def cpaEmu {τ : Type} (p : Cipher.Params) (sgnK : List Bool → PMF (List Bool))
    (O : Fin 1 × List Bool → StateT τ PMF (List Bool)) :
    Fin 1 × List Bool → StateT τ PMF (List Bool) := fun q s =>
  if (CPACipher.lorPair p false q.2).isSome then
    (O q s).bind fun r => (sgnK r.1).map fun t => (encodeTuple [r.1, t], r.2)
  else PMF.pure ([], s)

/-- **The law of the CPA adversary `B_cpa` of `A`** (Theorem 9.2): against the CPA challenger of
Experiment `b` of `e` with any key of `ℓ_e` bits, `B_cpa` run on the cipher's parameters outputs
what `A` outputs against the emulated challenger `cpaEmu` with `k_m ←R {0,1}^{ℓ_m}`. -/
def CPAReductionLaw (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
    (mac : Impl MAC.sig) (A B : Machine 1) : Prop :=
  ∀ ke : List Bool, ke.length = pE.keyLen → ∀ b : Bool,
    B.runWith (CPACipher.cpaOracle pE (Cipher.enc pE e ke) b) (Cipher.paramsWord pE) () =
      (uniformWord pM.keyLen).bind fun km =>
        A.runWith (cpaEmu (params secBits pE pM) (MAC.sign pM mac km)
            (CPACipher.cpaOracle pE (Cipher.enc pE e ke) b))
          (Cipher.paramsWord (params secBits pE pM)) ()

/-- Whether a query is well formed does not depend on `b`. -/
theorem lorPair_isSome (p : Cipher.Params) (b : Bool) (q : List Bool) :
    (CPACipher.lorPair p b q).isSome = (CPACipher.lorPair p false q).isSome := by
  unfold CPACipher.lorPair
  split
  · split_ifs <;> rfl
  · rfl

/-- The selected message of a well-formed query is a message. -/
theorem isMsg_of_lorPair {p : Cipher.Params} {b : Bool} {q m : List Bool}
    (h : CPACipher.lorPair p b q = some m) : Cipher.IsMsg p m := by
  unfold CPACipher.lorPair at h
  split at h
  · split_ifs at h with hc hb
    all_goals first | (cases h; exact hc.2.1) | (cases h; exact hc.1)
  · cases h

/-- **The CPA challenger of `E_EtM` with the key `k_e ++ k_m` is the emulated challenger.** -/
theorem cpaOracle_eq (h : IsEtMImpl secBits pE pM e mac impl) (ke km : List Bool)
    (hke : ke.length = pE.keyLen) (hkm : km.length = pM.keyLen) (b : Bool)
    (q : Fin 1 × List Bool) (s : Unit) :
    CPACipher.cpaOracle (params secBits pE pM) (AE.enc (params secBits pE pM) impl (ke ++ km)) b
        q s =
      cpaEmu (params secBits pE pM) (MAC.sign pM mac km)
        (CPACipher.cpaOracle pE (Cipher.enc pE e ke) b) q s := by
  have hl : CPACipher.lorPair (params secBits pE pM) b q.2 = CPACipher.lorPair pE b q.2 := rfl
  have hl0 : CPACipher.lorPair (params secBits pE pM) false q.2 =
      CPACipher.lorPair pE false q.2 := rfl
  unfold cpaEmu CPACipher.cpaOracle
  rw [hl, hl0, ← lorPair_isSome pE b q.2]
  rcases hm : CPACipher.lorPair pE b q.2 with _ | m
  · simp
  · simp only [Option.isSome_some, if_true]
    rw [(h ke km hke hkm).1 m (isMsg_of_lorPair hm), encLaw, PMF.map_bind, PMF.bind_map]
    congr 1
    funext c
    rw [PMF.map_comp]
    rfl

/-- **`CPAadv[A, E_EtM] = CPAadv[B, E]`**: for each `b`, Experiment `b` of Attack Game 5.2 against
`E_EtM` and against `E` (with a `B` with the reduction law) have the same law. -/
theorem cpaExp_eq (h : IsEtMImpl secBits pE pM e mac impl) (A B : Machine 1)
    (hB : CPAReductionLaw secBits pE pM e mac A B) (b : Bool) :
    CPACipher.cpaExp (params secBits pE pM) (AE.enc (params secBits pE pM) impl) b A =
      CPACipher.cpaExp pE (Cipher.enc pE e) b B := by
  unfold CPACipher.cpaExp
  show (BitString.uniformList (pE.keyLen + pM.keyLen)).bind _ = _
  rw [BitString.uniformList_add, PMF.bind_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ke hke => ?_
  have hke' := BitString.length_of_mem_support_uniformList hke
  rw [hB ke hke' b, PMF.bind_map]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun km hkm => ?_
  have hkm' := BitString.length_of_mem_support_uniformList hkm
  show A.runWith _ _ _ = A.runWith _ _ _
  congr 1
  funext q s
  exact cpaOracle_eq h ke km hke' hkm' b q s

/-- **CPA security of `E_EtM`, given the reduction.** If `E` is CPA secure with `λ_e` bits and
every CPA adversary `A` of `E_EtM` has a CPA adversary `B` of `E` with the reduction law and
`cost B ≤ R · cost A`, then `E_EtM` is CPA secure with `λ` bits as soon as `2^λ · R ≤ 2^λ_e`. -/
theorem cpaSecure_of_reduction (h : IsEtMImpl secBits pE pM e mac impl)
    (hSec : CPACipher.CPASecure pE e) (R : ℕ) (hR : 2 ^ secBits * R ≤ 2 ^ pE.secBits)
    (hred : ∀ A : Machine 1, ∃ B : Machine 1, CPAReductionLaw secBits pE pM e mac A B ∧
      B.cost ≤ R * A.cost) :
    AE.CPASecure (params secBits pE pM) impl := by
  unfold AE.CPASecure CPACipher.CPASecureFor
  intro A
  obtain ⟨B, hB, hc⟩ := hred A
  have hE := hSec B
  unfold IndistBits at hE ⊢
  rw [cpaExp_eq h A B hB false, cpaExp_eq h A B hB true]
  set d := outputsOne (CPACipher.cpaExp pE (Cipher.enc pE e) false B) -
    outputsOne (CPACipher.cpaExp pE (Cipher.enc pE e) true B)
  have hd0 : 0 ≤ d ^ 2 := sq_nonneg d
  have hRpos : (0 : ℝ) < R := by
    have h1 : 1 ≤ B.cost := Machine.one_le_cost _
    have : 0 < R * A.cost := by omega
    exact_mod_cast Nat.pos_of_mul_pos_right this
  have hR' : (2 : ℝ) ^ secBits * R ≤ 2 ^ pE.secBits := by exact_mod_cast hR
  have key : (2 : ℝ) ^ secBits * d ^ 2 * R ≤ (A.cost : ℝ) * R := by
    calc (2 : ℝ) ^ secBits * d ^ 2 * R = (2 ^ secBits * R) * d ^ 2 := by ring
      _ ≤ 2 ^ pE.secBits * d ^ 2 := mul_le_mul_of_nonneg_right hR' hd0
      _ ≤ B.cost := hE
      _ ≤ R * A.cost := by exact_mod_cast hc
      _ = (A.cost : ℝ) * R := by ring
  exact le_of_mul_le_mul_right key hRpos

/-! ### Theorem 9.2 -/

/-- **Theorem 9.2, given the reductions**: `E_EtM` is correct, CPA secure and has ciphertext
integrity with `λ` bits (the three propositions of `Foundations.AECipher`), if `E` is correct and
CPA secure with `λ_e` bits, `I` is correct and secure with `λ_m` bits, the ciphertexts of `E` are
messages of `I`, the reductions exist with cost factors `R_cpa`, `R_ci`, and
`2^λ · R_cpa ≤ 2^λ_e`, `2^λ · R_ci ≤ 2^λ_m`. -/
theorem secure_of_reductions (h : IsEtMImpl secBits pE pM e mac impl) (hct : CtIsMsg pE pM e)
    (hEc : Cipher.Correct pE e) (hMc : MAC.Correct pM mac) (hE : CPACipher.CPASecure pE e)
    (hM : MAC.Secure pM mac) (Rcpa Rci : ℕ) (hRcpa : 2 ^ secBits * Rcpa ≤ 2 ^ pE.secBits)
    (hRci : 2 ^ secBits * Rci ≤ 2 ^ pM.secBits)
    (hcpa : ∀ A : Machine 1, ∃ B : Machine 1, CPAReductionLaw secBits pE pM e mac A B ∧
      B.cost ≤ Rcpa * A.cost)
    (hci : ∀ A : Machine 1, ∃ B : Machine 1, CIReductionLaw secBits pE pM e mac A B ∧
      B.cost ≤ Rci * A.cost) :
    AE.Correct (params secBits pE pM) impl ∧ AE.CPASecure (params secBits pE pM) impl ∧
      AE.CISecure (params secBits pE pM) impl :=
  ⟨correct_of_isEtMImpl h hct hEc hMc, cpaSecure_of_reduction h hE Rcpa hRcpa hcpa,
    ciSecure_of_reduction h hct hM Rci hRci hci⟩

/-! ### Sanity -/

/-- `D_EtM` rejects every word that is not a pair `encodeTuple [c, t]`. -/
theorem decLaw_of_not_pair (ke km w : List Bool) (hw : ∀ c t, w ≠ encodeTuple [c, t]) :
    decLaw pE pM e mac ke km w = PMF.pure ([false], []) := by
  unfold decLaw
  rcases hd : decodeArgs 2 w with _ | ⟨_ | ⟨c, _ | ⟨t, _ | ⟨_, _⟩⟩⟩⟩
  all_goals try rfl
  exact absurd (decodeArgs_some hd).2.symm (hw c t)

end EtM

end Foundations
