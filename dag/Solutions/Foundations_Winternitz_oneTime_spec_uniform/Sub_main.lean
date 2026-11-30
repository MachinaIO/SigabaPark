import Definitions.Def_Foundations_WinternitzUniformR

open SigabaNeo Foundations

/-- With fixed lengths, sampling width and machine costs, the polynomial loss is eventually
dominated by the exponential one-way security budget. The two constants precede every parameter. -/
theorem solution :
    ∃ K d : ℕ, ∀ (p : Winternitz.Params) (k t : ℕ) (P : List Bool → List ℕ) (E : Machine),
    0 < p.msgLen → 0 < p.len → 0 < p.iters → p.chains * p.iters ≤ 2 ^ t →
    Winternitz.IntoRange p.msgLen p.iters p.chains P → Winternitz.DominationFree p.msgLen P →
    Winternitz.EncoderLaw p P E →
    ∀ g : Impl IterOneWay.sig, IterOneWay.WellDefined (Winternitz.owParams k p) g →
    (∀ x x' : List Bool, x.length = p.len → x'.length = p.len →
      IterOneWay.eval (Winternitz.owParams k p) g x =
        IterOneWay.eval (Winternitz.owParams k p) g x' → x = x') →
    ∃ (f : List Bool → List Bool) (impl : Impl Signature.sig),
      Lamport.Computes (Winternitz.owParams k p) g f ∧ Winternitz.IsWinternitzN p P f impl ∧
      Signature.cost impl ≤ K * Winternitz.uniformSize p k t E g ^ d ∧
      Signature.Correct (Winternitz.sigParams p) impl ∧
      (IterOneWay.OneWayOnIterates (Winternitz.owParams k p) g →
        (2 : ℝ) ^ p.secBits * (Lamport.posFactor (p.chains * p.iters) t *
          ((K * Winternitz.uniformSize p k t E g ^ d : ℕ) : ℝ)) ≤ 2 ^ k →
        Signature.QTimeSecure 1 (Winternitz.sigParams p) impl) := by
  obtain ⟨CI,di,hI⟩ := WinternitzUniform.uniform
  obtain ⟨CR,dr,hR⟩ := WinternitzUniformR.uniform
  refine ⟨CI+CR,di+dr,fun p k t P E hv hn hd ht hr hdf he g hw hinj => ?_⟩
  let Z := Winternitz.uniformSize p k t E g
  have hZ : 1≤Z := by unfold Z Winternitz.uniformSize;omega
  have hdom (a b c d : ℕ) (ha : a≤c) (hb : b≤d) : a*Z^b ≤ c*Z^d :=
    Nat.mul_le_mul ha (Nat.pow_le_pow_right hZ hb)
  have hq := Winternitz.one_le_positions p P hv hr hdf
  have hfun (x : List Bool) : ∃ y,IterOneWay.eval (Winternitz.owParams k p) g x=PMF.pure y := by
    obtain ⟨w,hw'⟩ := ElGamalM.run_pure_of_det _ (g.deterministic IterOneWay.Alg.eval rfl)
      (encodeTuple [Winternitz.owPw p k,x])
    unfold IterOneWay.eval
    rw [Glue.out1_eq_map _ _ (by rfl),← show Winternitz.owPw p k=IterOneWay.paramsWord (Winternitz.owParams k p)
      from rfl,hw',PMF.pure_map]
    exact ⟨_,rfl⟩
  let f : List Bool → List Bool := fun x => Classical.choose (hfun x)
  have hf : Lamport.Computes (Winternitz.owParams k p) g f := fun x _ => Classical.choose_spec (hfun x)
  have hfl := Winternitz.lenPres_of_wellDefined hf hw
  have hfi := Winternitz.injOn_of_eval hf hinj
  let I := WinternitzUniform.impl p k E he.deterministic g
  have hL := WinternitzUniform.laws p k P E he hr g f hf hfl hn
  refine ⟨f,I,hf,hL,(hI p k t E he.deterministic g).trans (hdom _ _ _ _ (by omega) (by omega)),
    Winternitz.correct_of_isWinternitzN p P f I hr hfl hL,fun how hpar => ?_⟩
  have hc : (0 : ℝ) ≤ Lamport.posFactor (p.chains*p.iters) t := by unfold Lamport.posFactor;positivity
  apply Winternitz.oneTimeSecure_of_reduction p k g f P I hv hr hdf hf hfl hfi hL how _ _ hc
    (Lamport.expSampler_posFactor hq ht) _ _ hpar
  intro A
  let G := g.machine IterOneWay.Alg.eval
  let B := WinternitzUniformR.machine p k t E G A
  refine ⟨B,Winternitz.reductionLaw_of_one p _ g f P hfl hfi _ A B
    (WinternitzUniformR.law p k t P E f g he hq hr hf hfl hn hd A),?_⟩
  apply (WinternitzUniformR.cost p k t E G A hq).trans
  exact Nat.mul_le_mul_right _ ((hR p k t E g).trans (hdom _ _ _ _ (by omega) (by omega)))
