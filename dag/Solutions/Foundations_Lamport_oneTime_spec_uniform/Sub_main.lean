import Definitions.Def_Foundations_LamportUniform

open SigabaNeo Foundations

/-- For fixed signature dimensions, sampling width and evaluation cost, the security condition eventually holds as the assumption level grows. -/
theorem solution : ∃ C c F d : ℕ, ∀ (p : Lamport.Params) (k t : ℕ),
    1 ≤ p.msgLen → 2 * p.msgLen ≤ 2 ^ t →
    ∀ g : Impl IterOneWay.sig, IterOneWay.WellDefined (Lamport.owParams k p.len) g →
      ∃ impl : Impl Signature.sig,
        Signature.cost impl ≤ C * (p.secBits + p.len + p.msgLen + k + 1) ^ c * IterOneWay.cost g ^ 6 ∧
        Signature.Correct (Lamport.sigParams p) impl ∧
        (IterOneWay.OneWayOnIterates (Lamport.owParams k p.len) g →
          (2 : ℝ) ^ p.secBits * (Lamport.posFactor (2 * p.msgLen) t *
            ((F * (p.secBits + p.len + p.msgLen + k + t + 1) ^ d * IterOneWay.cost g ^ 6 : ℕ) : ℝ))
              ≤ 2 ^ k → Signature.QTimeSecure 1 (Lamport.sigParams p) impl) := by
  obtain ⟨C,c,hC⟩ := LamportUniform.uniform
  obtain ⟨F,d,hF⟩ := LamportUniformR.overhead_uniform
  refine ⟨C,c,F,d,fun p k t hv ht g hw => ?_⟩
  obtain ⟨f,hf⟩ := LamportUniform.computes_exists p k g
  have hfl := Lamport.length_of_wellDefined hf hw
  have hL := LamportUniform.laws p k g f hf hfl
  refine ⟨LamportUniform.impl p k g,(LamportUniform.cost_le p k g).trans
    (Nat.mul_le_mul_right _ (hC p k)),Lamport.correct_of_isLamportN p f _ hL,fun how hpar => ?_⟩
  have hc : (0 : ℝ) ≤ Lamport.posFactor (2*p.msgLen) t := by unfold Lamport.posFactor;positivity
  apply Lamport.oneTimeSecure_of_reductionLawN p k g f _ hv hf hL how _ _ hc
    (Lamport.expSampler_posFactor (by omega) ht) _ _ hpar
  intro A
  let G := g.machine IterOneWay.Alg.eval
  refine ⟨LamportUniformR.machine p k t G A,LamportUniformR.machine_law p k t g f hv hf hfl A,?_⟩
  exact (LamportUniformR.machine_cost p k t G A hv).trans
    (Nat.mul_le_mul_right A.cost (Nat.mul_le_mul_right (G.cost^6) (hF p k t)))
