import Definitions.Def_Foundations_CramerShoup_KeyPack

/-!
# Cramer–Shoup key generation

Seven independent sampled exponents and a hash key are followed by four affine
exponentiation stages and a final packing pass. The clock and description
bounds compose with a fixed exponent independent of every scheme parameter.
-/

set_option maxHeartbeats 1600000

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog

variable (C : CramerShoup.Comp)

def keyOffset (i : ℕ) : Option ℕ := some (C.pH.keyLen + i * expFrameLen C)

theorem field_at_index (pre tail : List Bool) (vs : List ℕ) (i v : ℕ)
    (h : vs[i]? = some v) :
    FieldAt C (pre ++ encodeTuple (vs.map (ex C)) ++ tail)
      (some (pre.length + i*expFrameLen C)) v := by
  induction vs generalizing pre i with
  | nil => simp at h
  | cons u vs ih =>
    cases i with
    | zero =>
      simp at h
      subst v
      refine ⟨encodeTuple (vs.map (ex C)) ++ tail, ?_⟩
      simp [Prog.encodeTuple_cons, List.append_assoc]
    | succ i =>
      have hh := ih (pre ++ MultiTapeTM.frame (ex C u)) i (by simpa using h)
      have hl : (pre ++ MultiTapeTM.frame (ex C u)).length =
          pre.length + expFrameLen C := by simp [expFrameLen, ex, length_toBits]
      rw [hl, show pre.length + expFrameLen C + i * expFrameLen C =
        pre.length + (i+1)*expFrameLen C by ring] at hh
      simpa only [List.map_cons, Prog.encodeTuple_cons, List.append_assoc] using hh

def exps (a : ℕ) (r : CramerShoup.Rest) : List ℕ := [a,r.σ,r.τ,r.σ₁,r.τ₁,r.σ₂,r.τ₂]

theorem key_field (a : ℕ) (r : CramerShoup.Rest) (hs : r.s.length = C.pH.keyLen)
    (tail : List Bool) (i v : ℕ) (h : (exps a r)[i]? = some v) :
    FieldAt C (keyMaterial C a r ++ tail) (keyOffset C i) v := by
  simpa only [hs, keyOffset, exps, keyMaterial, List.map_cons, List.map_nil] using field_at_index C r.s tail (exps a r) i v h

def secretFields (r : CramerShoup.Rest) : List Bool :=
  encodeTuple [ex C r.σ, ex C r.τ, ex C r.σ₁, ex C r.τ₁, ex C r.σ₂, ex C r.τ₂]

def groupFields (a : ℕ) (r : CramerShoup.Rest) : List Bool :=
  encodeTuple [C.P.elt a, C.P.elt (CramerShoup.hE C a r),
    C.P.elt (CramerShoup.h1E C a r), C.P.elt (CramerShoup.h2E C a r)]

theorem length_secretFields (r : CramerShoup.Rest) : (secretFields C r).length = 6*expFrameLen C := by
  simp [secretFields, Prog.encodeTuple_cons, Prog.encodeTuple_nil, ex, expFrameLen, length_toBits]; omega

theorem length_groupFields (a : ℕ) (r : CramerShoup.Rest) :
    (groupFields C a r).length = 4*groupFrameLen C := by
  simp [groupFields, Prog.encodeTuple_cons, Prog.encodeTuple_nil, groupFrameLen, length_elt]; omega

theorem keyMaterial_form (a : ℕ) (r : CramerShoup.Rest) : keyMaterial C a r =
    r.s ++ MultiTapeTM.frame (ex C a) ++ secretFields C r := by
  simp [keyMaterial, secretFields, Prog.encodeTuple_cons, List.append_assoc]

theorem material_tail_le (a : ℕ) (r : CramerShoup.Rest) (hs : r.s.length = C.pH.keyLen)
    (tail : List Bool) (h : tail.length ≤ 4*groupFrameLen C) :
    (keyMaterial C a r ++ tail).length ≤ nn C := by
  have hw := width_le_Sz C
  have hk : C.pH.keyLen ≤ Sz C := by unfold Sz; omega
  rw [keyMaterial_form]
  simp only [List.length_append, hs, Prog.length_frame, ex, length_toBits, length_secretFields]
  unfold expFrameLen W DHM.DHImpl.W nn Nb
  unfold groupFrameLen at h
  omega

/-- The deterministic portion of key generation. -/
noncomputable def deriveKeys : Machine :=
  (keyPowerM C (keyOffset C 0) (keyOffset C 0) none).andThenLin
    ((keyPowerM C (keyOffset C 0) (keyOffset C 1) (keyOffset C 2)).andThenLin
      ((keyPowerM C (keyOffset C 0) (keyOffset C 3) (keyOffset C 4)).andThenLin
        ((keyPowerM C (keyOffset C 0) (keyOffset C 5) (keyOffset C 6)).andThenLin (keyPackM C))))

theorem run_deriveKeys (hv : C.P.Valid) (a : ℕ) (r : CramerShoup.Rest)
    (hs : r.s.length = C.pH.keyLen) (ha : a < C.P.q) (hσ : r.σ < C.P.q) (hτ : r.τ < C.P.q)
    (hσ₁ : r.σ₁ < C.P.q) (hτ₁ : r.τ₁ < C.P.q) (hσ₂ : r.σ₂ < C.P.q) (hτ₂ : r.τ₂ < C.P.q) :
    (deriveKeys C).run (keyMaterial C a r) =
      PMF.pure (encodeTuple [CramerShoup.pkWord C a r, st C r]) := by
  let x := keyMaterial C a r
  let g0 := MultiTapeTM.frame (C.P.elt a)
  let g1 := MultiTapeTM.frame (C.P.elt (CramerShoup.hE C a r))
  let g2 := MultiTapeTM.frame (C.P.elt (CramerShoup.h1E C a r))
  let g3 := MultiTapeTM.frame (C.P.elt (CramerShoup.h2E C a r))
  have lg (v : ℕ) : (MultiTapeTM.frame (C.P.elt v)).length = groupFrameLen C := by
    simp [groupFrameLen, length_elt]
  have step0 : (keyPowerM C (keyOffset C 0) (keyOffset C 0) none).run x = PMF.pure (x ++ g0) := by
    have h := run_keyPowerM C hv ha ha hv.2.1.pos (x ++ []) (material_tail_le C a r hs [] (by simp))
      (key_field C a r hs [] 0 a rfl) (key_field C a r hs [] 0 a rfl)
      (show FieldAt C (x ++ []) none 0 from rfl)
    simpa [g0, Nat.mod_eq_of_lt ha] using h
  have step1 : (keyPowerM C (keyOffset C 0) (keyOffset C 1) (keyOffset C 2)).run
      (x ++ (g0)) = PMF.pure ((x ++ (g0)) ++ g1) := by
    apply run_keyPowerM C hv ha hσ hτ
    · apply material_tail_le C a r hs
      simp only [g0, List.length_append, lg]
      omega
    · exact key_field C a r hs _ 0 _ rfl
    · exact key_field C a r hs _ 1 _ rfl
    · exact key_field C a r hs _ 2 _ rfl
  have step2 : (keyPowerM C (keyOffset C 0) (keyOffset C 3) (keyOffset C 4)).run
      (x ++ (g0 ++ g1)) = PMF.pure ((x ++ (g0 ++ g1)) ++ g2) := by
    apply run_keyPowerM C hv ha hσ₁ hτ₁
    · apply material_tail_le C a r hs
      simp only [g0, g1, List.length_append, lg]
      omega
    · exact key_field C a r hs _ 0 _ rfl
    · exact key_field C a r hs _ 3 _ rfl
    · exact key_field C a r hs _ 4 _ rfl
  have step3 : (keyPowerM C (keyOffset C 0) (keyOffset C 5) (keyOffset C 6)).run
      (x ++ (g0 ++ g1 ++ g2)) = PMF.pure ((x ++ (g0 ++ g1 ++ g2)) ++ g3) := by
    apply run_keyPowerM C hv ha hσ₂ hτ₂
    · apply material_tail_le C a r hs
      simp only [g0, g1, g2, List.length_append, lg]
      omega
    · exact key_field C a r hs _ 0 _ rfl
    · exact key_field C a r hs _ 5 _ rfl
    · exact key_field C a r hs _ 6 _ rfl
  rw [deriveKeys, Machine.run_andThenLin, step0, PMF.pure_bind, Machine.run_andThenLin, step1,
    PMF.pure_bind, Machine.run_andThenLin, List.append_assoc x g0 g1, step2, PMF.pure_bind,
    Machine.run_andThenLin, List.append_assoc x (g0 ++ g1) g2, step3, PMF.pure_bind]
  have hg : g0 ++ g1 ++ g2 ++ g3 = groupFields C a r := by
    simp [g0, g1, g2, g3, groupFields, Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.append_assoc]
  have h := run_keyPackM C r.s (MultiTapeTM.frame (ex C a)) (secretFields C r) (groupFields C a r)
    hs (by simp [expFrameLen, ex, length_toBits]) (length_secretFields C r) (length_groupFields C a r)
  simpa only [x, keyMaterial_form, ← hg, List.append_assoc, CramerShoup.pkWord, st,
    Prog.encodeTuple_cons, secretFields, g0, g1, g2, g3, Prog.encodeTuple_nil, List.append_nil] using h

noncomputable def keyGenM (t : ℕ) : Machine := (keyDraws C t 7).andThenLin (deriveKeys C)

theorem rest_bounds (hv : C.P.Valid) (t : ℕ) {r : CramerShoup.Rest}
    (hr : r ∈ (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).support) :
    r.s.length = C.pH.keyLen ∧ r.σ < C.P.q ∧ r.τ < C.P.q ∧ r.σ₁ < C.P.q ∧
      r.τ₁ < C.P.q ∧ r.σ₂ < C.P.q ∧ r.τ₂ < C.P.q := by
  simp only [CramerShoup.restLaw, PMF.mem_support_bind_iff, PMF.support_pure,
    Set.mem_singleton_iff] at hr
  obtain ⟨s, hs, σ, hσ, τ, hτ, σ₁, hσ₁, τ₁, hτ₁, σ₂, hσ₂, τ₂, hτ₂, rfl⟩ := hr
  exact ⟨BitString.length_of_mem_support_uniformList hs, DHM.DHImpl.mem_support_expSampler hv.2.1.pos hσ,
    DHM.DHImpl.mem_support_expSampler hv.2.1.pos hτ, DHM.DHImpl.mem_support_expSampler hv.2.1.pos hσ₁,
    DHM.DHImpl.mem_support_expSampler hv.2.1.pos hτ₁, DHM.DHImpl.mem_support_expSampler hv.2.1.pos hσ₂,
    DHM.DHImpl.mem_support_expSampler hv.2.1.pos hτ₂⟩

theorem run_keyGenM (hv : C.P.Valid) (t : ℕ) (x : List Bool) :
    (keyGenM C t).run x = (NumberKit.expSampler C.P.q t).bind fun a =>
      (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).map fun r =>
        encodeTuple [CramerShoup.pkWord C a r, st C r] := by
  rw [keyGenM, Machine.run_andThenLin, run_keyMaterial C hv, PMF.bind_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro a ha
  rw [PMF.bind_map, ← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  obtain ⟨hs,hσ,hτ,hσ₁,hτ₁,hσ₂,hτ₂⟩ := rest_bounds C hv t hr
  exact run_deriveKeys C hv a r hs (DHM.DHImpl.mem_support_expSampler hv.2.1.pos ha)
    hσ hτ hσ₁ hτ₁ hσ₂ hτ₂

theorem keyOffset_le (i : ℕ) (hi : i ≤ 6) : (keyOffset C i).getD 0 ≤ nn C := by
  have hw := width_le_Sz C
  have hk : C.pH.keyLen ≤ Sz C := by unfold Sz; omega
  have hm := Nat.mul_le_mul_right (expFrameLen C) hi
  simp only [keyOffset, Option.getD_some]
  unfold nn Nb expFrameLen W DHM.DHImpl.W at *
  omega

private theorem chainBound {A B : Machine} {a b : ℕ} (ha : A.cost ≤ a) (hb : B.cost ≤ b) :
    (A.andThenLin B).cost ≤ 500000*a*b :=
  (Machine.cost_andThenLin_le_mul A B).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb)

theorem cost_keyGenM (t : ℕ) :
    (keyGenM C t).cost ≤ 500000^12 * KMX^13 * X C t ^ 52 := by
  have h0 := keyOffset_le C 0 (by decide)
  have hK := cost_keyDraws C t 7
  have hp0 := cost_keyPowerM C t _ _ none h0 h0 (Nat.zero_le _)
  have hp1 := cost_keyPowerM C t _ _ _ h0 (keyOffset_le C 1 (by decide)) (keyOffset_le C 2 (by decide))
  have hp2 := cost_keyPowerM C t _ _ _ h0 (keyOffset_le C 3 (by decide)) (keyOffset_le C 4 (by decide))
  have hp3 := cost_keyPowerM C t _ _ _ h0 (keyOffset_le C 5 (by decide)) (keyOffset_le C 6 (by decide))
  unfold keyGenM deriveKeys
  calc
    _ ≤ 500000 * ((500000*KMX)^7 * KMX * X C t ^ (4*(7+1))) *
        (500000 * (KMX * X C t ^ 4) * (500000 * (KMX * X C t ^ 4) *
          (500000 * (KMX * X C t ^ 4) * (500000 * (KMX * X C t ^ 4) * (KMX * X C t ^ 4))))) := by
      exact chainBound hK (chainBound hp0 (chainBound hp1 (chainBound hp2 (chainBound hp3 (cost_keyPackM C t)))))
    _ = _ := by ring

theorem keyGen_law (hv : C.P.Valid) (t : ℕ) (impl : Impl PKE.sig)
    (hg : impl.machine PKE.Alg.keyGen = keyGenM C t) :
    PKE.keyGen C.p impl = (NumberKit.expSampler C.P.q t).bind fun a =>
      (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).map fun r =>
        (CramerShoup.pkWord C a r, st C r) := by
  simp only [PKE.keyGen, out2, Impl.run, hg, run_keyGenM C hv, PMF.map_bind, PMF.map_comp]
  congr 1
  funext a
  congr 1
  funext r
  change ((decodeTuple 2 (encodeTuple [_, _])).getD 0 [], (decodeTuple 2 (encodeTuple [_, _])).getD 1 []) = _
  rw [show 2 = [CramerShoup.pkWord C a r, st C r].length by rfl, decodeTuple_encodeTuple]
  rfl

end Foundations.CSM
