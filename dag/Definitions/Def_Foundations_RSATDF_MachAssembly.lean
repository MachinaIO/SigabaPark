import Definitions.Def_Foundations_RSATDF_MachSpecs

/-!
# Assembling the RSA trapdoor machines from their specifications

`machines_of_specs`: from the four machine specifications of `Def_Foundations_RSATDF_MachSpecs`
(`FSpec`, `SSpec`, `ISpec`, and `GSpec` given the primality and modular-inverse programs), the
conclusion of `Foundations.RSATDF.machines_of_progs`: for every admissible `rp`, every `T` and
every fallback pair `fb ∈ primePairs`, an implementation of the trapdoor function scheme that is
correct (`TDF.Correct`), whose law of `(pk, y, x)` is exactly `idealTriples rp T fb`, and whose
cost is polynomial in `ℓ + T + λ + size e + 1`.

* `pairSampler_support`: every pair the sampler may output is a pair of distinct good primes.
* `out1_of_run_map`, `out2_of_run_map`, `out1_of_run_pure`: the output laws of `out1`/`out2` from
  the law of a machine's run.
* `machines_of_specs`: the assembly (correctness by `MachineLemmas.rsa_inv`, the law by PMF
  algebra, the cost by summing the four bounds).
-/

namespace Foundations.RSATDF.MachAssembly

open SigabaNeo Foundations RSA MachCommon

/-! ### The support of the pair sampler -/

theorem pairSampler_support (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ)
    (hfb : fb ∈ RSA.primePairs rp.primeBits rp.e) (pq : ℕ × ℕ)
    (h : pq ∈ (RSATDF.pairSampler rp T fb).support) :
    pq ∈ RSA.primePairs rp.primeBits rp.e := by
  rw [RSATDF.pairSampler, PMF.mem_support_bind_iff] at h
  obtain ⟨op, hop, h⟩ := h
  cases op with
  | none =>
    simp only [Option.elim, PMF.support_pure, Set.mem_singleton_iff] at h
    exact h ▸ hfb
  | some p =>
    have hp : p ∈ goodPrimes rp.primeBits rp.e :=
      MachineLemmas.mem_support_tryLoop_some _ _ _ hop
    simp only [Option.elim, PMF.support_map, Set.mem_image] at h
    obtain ⟨oq, hoq, rfl⟩ := h
    cases oq with
    | none => exact hfb
    | some q =>
      have hq := MachineLemmas.mem_support_tryLoop_some _ _ _ hoq
      rw [Finset.mem_erase] at hq
      simp only [RSA.primePairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp, hq.2⟩, Ne.symm hq.1⟩

theorem primePairs_facts {ℓ e : ℕ} {pq : ℕ × ℕ} (h : pq ∈ RSA.primePairs ℓ e) :
    pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≠ pq.2 ∧ 1 ≤ pq.1 * pq.2 ∧ pq.1 * pq.2 < 2 ^ (2 * ℓ) := by
  simp only [RSA.primePairs, Finset.mem_filter, Finset.mem_product] at h
  obtain ⟨⟨h1, h2⟩, hne⟩ := h
  have hp1 := (Finset.mem_filter.mp h1).2.1
  have hp2 := (Finset.mem_filter.mp h2).2.1
  have b1 := RSATDF.mem_goodPrimes h1
  have b2 := RSATDF.mem_goodPrimes h2
  refine ⟨hp1, hp2, hne, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp1.ne_zero hp2.ne_zero), ?_⟩
  calc pq.1 * pq.2 < 2 ^ ℓ * 2 ^ ℓ := Nat.mul_lt_mul'' b1.2 b2.2
    _ = 2 ^ (2 * ℓ) := by rw [← pow_add, two_mul]

/-! ### Output laws from runs -/

theorem out1_of_run_map {Alg : Type} {sig : Alg → AlgSig} (im : Impl sig) (a : Alg)
    (pw : List Bool) (xs : List (List Bool)) {β : Type} (μ : PMF β) (y : β → List Bool)
    (hlen : (sig a).outputs.length = 1)
    (h : (im.machine a).run (encodeTuple (pw :: xs)) = μ.map fun u => encodeTuple [y u]) :
    out1 im a pw xs = μ.map y := by
  simp only [out1, Impl.run, h, PMF.map_comp, hlen]
  congr 1
  funext u
  simp only [Function.comp_apply]
  rw [show (1 : ℕ) = [y u].length from rfl, decodeTuple_encodeTuple]
  rfl

theorem out2_of_run_map {Alg : Type} {sig : Alg → AlgSig} (im : Impl sig) (a : Alg)
    (pw : List Bool) (xs : List (List Bool)) {β : Type} (μ : PMF β) (y₁ y₂ : β → List Bool)
    (hlen : (sig a).outputs.length = 2)
    (h : (im.machine a).run (encodeTuple (pw :: xs)) = μ.map fun u => encodeTuple [y₁ u, y₂ u]) :
    out2 im a pw xs = μ.map fun u => (y₁ u, y₂ u) := by
  simp only [out2, Impl.run, h, PMF.map_comp, hlen]
  congr 1
  funext u
  simp only [Function.comp_apply]
  rw [show (2 : ℕ) = [y₁ u, y₂ u].length from rfl, decodeTuple_encodeTuple]
  rfl

theorem out1_of_run_pure {Alg : Type} {sig : Alg → AlgSig} (im : Impl sig) (a : Alg)
    (pw : List Bool) (xs : List (List Bool)) (y : List Bool)
    (hlen : (sig a).outputs.length = 1)
    (h : (im.machine a).run (encodeTuple (pw :: xs)) = PMF.pure (encodeTuple [y])) :
    out1 im a pw xs = PMF.pure y := by
  simp only [out1, Impl.run, h, PMF.pure_map, hlen]
  rw [show (1 : ℕ) = [y].length from rfl, decodeTuple_encodeTuple]
  rfl

theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha]
    simp

/-! ### The implementation -/

/-- The implementation with the machines `G`, `F`, `I`, `Samp`. -/
def mkImpl (MG MF MI MS : Machine) (hF : MF.Deterministic) (hI : MI.Deterministic) :
    Impl TDF.sig where
  machine a := if a = TDF.Alg.keyGen then MG else if a = TDF.Alg.eval then MF
    else if a = TDF.Alg.invert then MI else MS
  deterministic a h := by
    fin_cases a
    · simp [TDF.sig, TDF.Alg.keyGen] at h
    · simpa [TDF.Alg.keyGen, TDF.Alg.eval] using hF
    · simpa [TDF.Alg.keyGen, TDF.Alg.eval, TDF.Alg.invert] using hI
    · simp [TDF.sig, TDF.Alg.keyGen, TDF.Alg.eval, TDF.Alg.invert] at h

section
variable (MG MF MI MS : Machine) (hF : MF.Deterministic) (hI : MI.Deterministic)

theorem mkImpl_G : (mkImpl MG MF MI MS hF hI).machine TDF.Alg.keyGen = MG := by
  simp [mkImpl]

theorem mkImpl_F : (mkImpl MG MF MI MS hF hI).machine TDF.Alg.eval = MF := by
  simp [mkImpl, TDF.Alg.keyGen, TDF.Alg.eval]

theorem mkImpl_I : (mkImpl MG MF MI MS hF hI).machine TDF.Alg.invert = MI := by
  simp [mkImpl, TDF.Alg.keyGen, TDF.Alg.eval, TDF.Alg.invert]

theorem mkImpl_S : (mkImpl MG MF MI MS hF hI).machine TDF.Alg.samp = MS := by
  simp [mkImpl, TDF.Alg.keyGen, TDF.Alg.eval, TDF.Alg.invert, TDF.Alg.samp]

end

theorem pow_mono_le {X a D : ℕ} (hX : 1 ≤ X) (ha : a ≤ D) (C : ℕ) : C * X ^ a ≤ C * X ^ D :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX ha)

/-! ### The assembly -/

theorem machines_of_specs (hF : MachSpecs.FSpec) (hS : MachSpecs.SSpec) (hI : MachSpecs.ISpec)
    (hG : RSATDF.PrimalityProg → RSATDF.InvModProg → MachSpecs.GSpec) :
    RSATDF.PrimalityProg → RSATDF.InvModProg →
      ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ),
        fb ∈ RSA.primePairs rp.primeBits rp.e → RSA.Admissible rp →
        ∃ impl : Impl TDF.sig, TDF.Correct tp impl ∧
          (TDF.draw tp impl).map RSATDF.obs = RSATDF.idealTriples rp T fb ∧
          TDF.cost impl ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1) ^ d := by
  intro hPP hIM
  obtain ⟨CF, dF, hF⟩ := hF
  obtain ⟨CS, dS, hS⟩ := hS
  obtain ⟨CI, dI, hI⟩ := hI
  obtain ⟨CG, dG, hG⟩ := hG hPP hIM
  refine ⟨CG + CF + CI + CS, max (max dG dF) (max dI dS), ?_⟩
  intro tp rp T fb hfb hadm
  have hℓ : 3 ≤ rp.primeBits := hadm.1
  obtain ⟨MF, hMFd, hMFc, hMF⟩ := hF tp rp hℓ
  obtain ⟨MS, hMSc, hMS⟩ := hS tp rp T hℓ
  obtain ⟨MI, hMId, hMIc, hMI1, hMI2⟩ := hI tp rp T hℓ
  obtain ⟨MG, dOf, hMGc, hdOf, hMG⟩ := hG tp rp T fb hfb hadm
  set W := 2 * rp.primeBits with hW
  let impl := mkImpl MG MF MI MS hMFd hMId
  -- the four laws
  have hkey : TDF.keyGen tp impl = (RSATDF.pairSampler rp T fb).map fun pq =>
      (natWord W (pq.1 * pq.2), skWord rp (pq.1 * pq.2) (dOf pq)) := by
    refine out2_of_run_map impl TDF.Alg.keyGen _ [] _ _ _ rfl ?_
    rw [mkImpl_G]; exact hMG
  have hsamp : ∀ n, 1 ≤ n → n < 2 ^ W → TDF.samp tp impl (natWord W n) =
      (RSATDF.xLoop rp n T).map fun ox => natWord W (ox.getD 0) := by
    intro n h1 h2
    refine out1_of_run_map impl TDF.Alg.samp _ [_] _ _ rfl ?_
    rw [mkImpl_S]; exact hMS n h1 h2
  have heval : ∀ n x, 1 ≤ n → n < 2 ^ W → x < n →
      TDF.eval tp impl (natWord W n) (natWord W x) = PMF.pure (natWord W (x ^ rp.e % n)) := by
    intro n x h1 h2 h3
    refine out1_of_run_pure impl TDF.Alg.eval _ [_, _] _ rfl ?_
    rw [mkImpl_F]; exact hMF n x h1 h2 h3
  have hinv1 : ∀ n dd v, 1 ≤ n → n < 2 ^ W → dd < 2 ^ dWidth rp → v < n →
      TDF.invert tp impl (skWord rp n dd) (natWord W v) =
        PMF.pure (natWord W (if T = 0 then 0 else v ^ dd % n)) := by
    intro n dd v h1 h2 h3 h4
    refine out1_of_run_pure impl TDF.Alg.invert _ [_, _] _ rfl ?_
    rw [mkImpl_I]; exact hMI1 n dd v h1 h2 h3 h4
  have hinv2 : ∀ n dd y, 1 ≤ n → n < 2 ^ W → dd < 2 ^ dWidth rp →
      ∃ z, z < n ∧ (T = 0 → z = 0) ∧
        TDF.invert tp impl (skWord rp n dd) y = PMF.pure (natWord W z) := by
    intro n dd y h1 h2 h3
    obtain ⟨z, hz1, hz2, hz3⟩ := hMI2 n dd y h1 h2 h3
    refine ⟨z, hz1, hz2, out1_of_run_pure impl TDF.Alg.invert _ [_, _] _ rfl ?_⟩
    rw [mkImpl_I]; exact hz3
  -- the support of the x-loop
  have hxsupp : ∀ n ox, 1 ≤ n → ox ∈ (RSATDF.xLoop rp n T).support →
      ox.getD 0 < n ∧ (T = 0 → ox.getD 0 = 0) := by
    intro n ox h1 hox
    cases ox with
    | none => exact ⟨by simp only [Option.getD_none]; omega, fun _ => rfl⟩
    | some x =>
      have hx := MachineLemmas.mem_support_tryLoop_some _ _ _ hox
      refine ⟨by simpa using hx, fun hT => ?_⟩
      subst hT
      simp [RSATDF.xLoop, RSATDF.tryLoop_zero] at hox
  -- key pairs
  have hkeysupp : ∀ pk sk, (pk, sk) ∈ (TDF.keyGen tp impl).support →
      ∃ pq ∈ RSA.primePairs rp.primeBits rp.e,
        pk = natWord W (pq.1 * pq.2) ∧ sk = skWord rp (pq.1 * pq.2) (dOf pq) := by
    intro pk sk h
    rw [hkey, PMF.support_map, Set.mem_image] at h
    obtain ⟨pq, hpq, he⟩ := h
    simp only [Prod.mk.injEq] at he
    exact ⟨pq, pairSampler_support rp T fb hfb pq hpq, he.1.symm, he.2.symm⟩
  refine ⟨impl, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- correctness (1)
    intro pk sk x hk hx
    obtain ⟨pq, hpq, rfl, rfl⟩ := hkeysupp pk sk hk
    obtain ⟨hp, hq, hne, hn1, hn2⟩ := primePairs_facts hpq
    obtain ⟨hd1, hd2⟩ := hdOf pq hpq
    rw [hsamp _ hn1 hn2, PMF.support_map, Set.mem_image] at hx
    obtain ⟨ox, hox, rfl⟩ := hx
    obtain ⟨hlt, hT0⟩ := hxsupp _ ox hn1 hox
    rw [heval _ _ hn1 hn2 hlt, PMF.pure_bind,
      hinv1 _ _ _ hn1 hn2 hd1 (Nat.mod_lt _ (by omega))]
    have : (if T = 0 then 0 else (ox.getD 0 ^ rp.e % (pq.1 * pq.2)) ^ dOf pq % (pq.1 * pq.2)) =
        ox.getD 0 := by
      split_ifs with hT
      · exact (hT0 hT).symm
      · exact MachineLemmas.rsa_inv hp hq hne hd2 hlt
    rw [this]
    simp
  · -- correctness (2)
    intro pk sk y x hk hx
    obtain ⟨pq, hpq, rfl, rfl⟩ := hkeysupp pk sk hk
    obtain ⟨hp, hq, hne, hn1, hn2⟩ := primePairs_facts hpq
    obtain ⟨hd1, hd2⟩ := hdOf pq hpq
    obtain ⟨z, hz1, hz2, hz3⟩ := hinv2 _ _ y hn1 hn2 hd1
    rw [hz3, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    rw [hsamp _ hn1 hn2, PMF.support_map, Set.mem_image]
    by_cases hT : T = 0
    · refine ⟨none, ?_, by simp [hz2 hT]⟩
      subst hT
      simp [RSATDF.xLoop, RSATDF.tryLoop_zero]
    · refine ⟨some z, ?_, rfl⟩
      exact (MachineLemmas.mem_support_xLoop rp _ T (by omega) hn2.le z).mpr hz1
  · -- the law
    rw [TDF.draw, PMF.map_bind, hkey, PMF.bind_map, RSATDF.idealTriples]
    refine bind_congr_support _ _ _ fun pq hpq => ?_
    have hpq' := pairSampler_support rp T fb hfb pq hpq
    obtain ⟨hp, hq, hne, hn1, hn2⟩ := primePairs_facts hpq'
    simp only [Function.comp_apply]
    rw [PMF.map_bind, hsamp _ hn1 hn2, PMF.bind_map, ← PMF.bind_pure_comp]
    refine bind_congr_support _ _ _ fun ox hox => ?_
    obtain ⟨hlt, -⟩ := hxsupp _ ox hn1 hox
    simp only [Function.comp_apply]
    rw [heval _ _ hn1 hn2 hlt, PMF.map_comp, PMF.pure_map]
    rfl
  · -- the cost
    have hX : 1 ≤ rp.primeBits + T + tp.secBits + rp.e.size + 1 := by omega
    set X := rp.primeBits + T + tp.secBits + rp.e.size + 1 with hXdef
    have hFX : MF.time + MF.descLen ≤ CF * X ^ max (max dG dF) (max dI dS) :=
      hMFc.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans
        (pow_mono_le hX (by omega) _))
    have hSX : MS.time + MS.descLen ≤ CS * X ^ max (max dG dF) (max dI dS) :=
      hMSc.trans (pow_mono_le hX (by omega) _)
    have hIX : MI.time + MI.descLen ≤ CI * X ^ max (max dG dF) (max dI dS) :=
      hMIc.trans (pow_mono_le hX (by omega) _)
    have hGX : MG.time + MG.descLen ≤ CG * X ^ max (max dG dF) (max dI dS) :=
      hMGc.trans (pow_mono_le hX (by omega) _)
    have hc : TDF.cost impl = (MG.time + MG.descLen) + (MF.time + MF.descLen) +
        (MI.time + MI.descLen) + (MS.time + MS.descLen) := by
      simp only [TDF.cost, impl, mkImpl_G, mkImpl_F, mkImpl_I, mkImpl_S]
      ring
    rw [hc, add_mul, add_mul, add_mul]
    omega

end Foundations.RSATDF.MachAssembly
