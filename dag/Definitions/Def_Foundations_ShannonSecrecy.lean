import Definitions.Def_Foundations_Cipher

/-!
# Perfect secrecy for finite Shannon ciphers

Boneh–Shoup v0.6, Theorems 2.1, 2.3, 2.4 and 2.5, pp. 8–13.
The equality-of-laws formulation also applies to randomized implementations of
`Foundations.ShannonCipher`. Key counting uses the book's deterministic encryption
function and a nonempty finite uniform key space. The independence experiment samples
the message from its given prior, then draws the conditional ciphertext. The prior
needs full support only for the converse.
-/

namespace Foundations.ShannonSecrecy

open Cslib
open scoped ENNReal

variable {K M C : Type} [Fintype K] [Nonempty K]

/-- The output law of deterministic encryption with an independent uniform key. -/
noncomputable def encryptLaw (E : K → M → C) (m : M) : PMF C :=
  (Probability.PMF.uniformOfFintype K).map fun k => E k m

/-- The keys taking message m to ciphertext c. -/
noncomputable def fiber (E : K → M → C) (m : M) (c : C) : Finset K := by
  classical
  exact Finset.univ.filter fun k => c = E k m

/-- All messages induce the same ciphertext law (Theorem 2.1(iii)). -/
def Perfect (L : M → PMF C) : Prop := ∀ m n, L m = L n

/-- Product factorization of the actual joint point probabilities using their marginals. -/
def Independent (μ : PMF M) (L : M → PMF C) : Prop :=
  ∀ m c, (μ.bind fun x => (L x).bind fun y => PMF.pure (x,y)) (m,c) =
    μ m * (μ.bind L) c

theorem fiber_mass (E : K → M → C) (m : M) (c : C) :
    encryptLaw E m c = ((fiber E m c).card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
  classical
  simp [encryptLaw, PMF.map_apply, tsum_fintype, fiber, ← Finset.sum_filter]

theorem key_count_iff [Nonempty M] (E : K → M → C) :
    Perfect (encryptLaw E) ↔ ∀ c, ∃ N : ℕ, ∀ m, (fiber E m c).card = N := by
  have hk : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro h c
    obtain ⟨m₀⟩ := ‹Nonempty M›
    refine ⟨(fiber E m₀ c).card, fun m => ?_⟩
    have he := congrArg (fun p : PMF C => p c) (h m m₀)
    change encryptLaw E m c = encryptLaw E m₀ c at he
    rw [fiber_mass, fiber_mass, ENNReal.mul_left_inj (by simp) (by simp [hk])] at he
    exact_mod_cast he
  · intro h m n
    ext c
    obtain ⟨N,hN⟩ := h c
    rw [fiber_mass, fiber_mass, hN m, hN n]

theorem event_iff (L : M → PMF C) : Perfect L ↔
    ∀ m n (S : Set C), (L m).toOuterMeasure S = (L n).toOuterMeasure S := by
  constructor
  · intro h m n S
    rw [h m n]
  · intro h m n
    ext c
    simpa only [PMF.toOuterMeasure_apply_singleton] using h m n {c}

theorem independent_of_perfect (μ : PMF M) (L : M → PMF C) (h : Perfect L) :
    Independent μ L := by
  intro m c
  have he : L = fun _ => L m := funext fun n => h n m
  rw [Probability.PMF.bind_pair_apply, show μ.bind L = L m from
    (congrArg μ.bind he).trans (PMF.bind_const ..)]

theorem perfect_of_independent (μ : PMF M) (L : M → PMF C)
    (hμ : ∀ m, μ m ≠ 0) (h : Independent μ L) : Perfect L := by
  have he (m : M) (c : C) : L m c = μ.bind L c := by
    apply (ENNReal.mul_right_inj (hμ m) (μ.apply_ne_top m)).mp
    simpa only [Probability.PMF.bind_pair_apply] using h m c
  intro m n
  ext c
  exact (he m c).trans (he n c).symm

theorem cardinality_bound [Fintype M] [Nonempty M] (E : K → M → C) (D : K → C → M)
    (correct : ∀ k m, D k (E k m) = m) (secure : Perfect (encryptLaw E)) :
    Fintype.card M ≤ Fintype.card K := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  obtain ⟨k₀⟩ := ‹Nonempty K›
  let c := E k₀ m₀
  apply Fintype.card_le_of_surjective (fun k => D k c)
  intro m
  obtain ⟨N,hN⟩ := (key_count_iff E).mp secure c
  have h₀ : (fiber E m₀ c).Nonempty := ⟨k₀, by simp [fiber,c]⟩
  have hm : (fiber E m c).Nonempty := by
    rw [← Finset.card_pos, hN m, ← hN m₀]
    exact h₀.card_pos
  obtain ⟨k,hk⟩ := hm
  have ek : c = E k m := (Finset.mem_filter.mp hk).2
  exact ⟨k, ek ▸ correct k m⟩

/-- Applying the finite laws to the repository's machine-based cipher experiment. -/
theorem machine_iff (p : Cipher.Params) (I : SigabaNeo.Impl Cipher.sig) :
    Cipher.PerfectlySecure p I ↔
      Perfect (fun m : {m // Cipher.IsMsg p m} => Cipher.cipherLaw p I m.val) :=
  ⟨fun h m n => h _ _ m.property n.property, fun h m n hm hn => h ⟨m,hm⟩ ⟨n,hn⟩⟩

/-- Shannon's bound for the machine primitive, allowing randomized encryption and
decryption. Every finite collection of admissible messages needs at least that many keys. -/
theorem machine_key_bound (p : Cipher.Params) (I : SigabaNeo.Impl Cipher.sig)
    (correct : Cipher.Correct p I) (secure : Cipher.PerfectlySecure p I)
    (messages : Finset (List Bool)) (valid : ∀ m ∈ messages, Cipher.IsMsg p m) :
    messages.card ≤ 2 ^ p.keyLen := by
  classical
  rcases messages.eq_empty_or_nonempty with rfl | ⟨m₀, hm₀⟩
  · simp
  obtain ⟨c,hc⟩ := (Cipher.cipherLaw p I m₀).support_nonempty
  have key (m : messages) : ∃ k : Fin p.keyLen → Bool,
      c ∈ (Cipher.enc p I (List.ofFn k) m.val).support := by
    have h := secure m₀ m.val (valid _ hm₀) (valid _ m.property)
    rw [h] at hc
    obtain ⟨w,hw,he⟩ := (PMF.mem_support_bind_iff ..).mp hc
    obtain ⟨k,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
    exact ⟨k,he⟩
  choose k hk using key
  have uniqueOutput (m : messages) (z : List Bool)
      (hz : z ∈ (Cipher.dec p I (List.ofFn (k m)) c).support) : z = m.val := by
    have h := correct (List.ofFn (k m)) m.val (by simp) (valid _ m.property)
    have hz' : z ∈ (Cipher.decryptLaw p I (List.ofFn (k m)) m.val).support :=
      (PMF.mem_support_bind_iff ..).mpr ⟨c,hk m,hz⟩
    rw [(PMF.apply_eq_one_iff ..).mp h] at hz'
    exact hz'
  have inj : Function.Injective k := by
    intro m n he
    obtain ⟨z,hz⟩ := (Cipher.dec p I (List.ofFn (k m)) c).support_nonempty
    exact Subtype.ext ((uniqueOutput m z hz).symm.trans (uniqueOutput n z (he ▸ hz)))
  simpa using Fintype.card_le_of_injective k inj

end Foundations.ShannonSecrecy
