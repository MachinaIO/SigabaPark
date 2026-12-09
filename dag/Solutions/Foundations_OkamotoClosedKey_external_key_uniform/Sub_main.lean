import Definitions.Def_Foundations_OkamotoClosedKeyError

open SigabaNeo Foundations Foundations.DLog Foundations.Okamoto Foundations.OkamotoClosedKey Cslib Cslib.Probability.PMF

theorem solution :
    ∃ C d : ℕ, ∀ (P : ZpParams) (t : ℕ) (hv : P.Valid),
      (keygen P t).cost ≤ C*(P.width+t+1)^d ∧ ∀ h : ZMod P.q,
      letI := Schnorr.fact_q hv
      let U := uniformOfFintype (ZMod P.q)
      let packet := fun a b => encodeTuple [(model P hv h).vword ((model P hv h).linear 0 (a,b)),(model P hv h).xword (a,b)]
      (keygen P t).run (P.elt h.val)=(drawPair P.q t).map (fun ab => packet ab.1 ab.2) ∧
      ∀ {Y : Type} [Fintype Y] (test : List Bool → PMF Y),
        dist (((keygen P t).run (P.elt h.val)).bind test) (U.bind fun a => U.bind fun b => test (packet a b)) ≤
          2*((2^t%P.q : ℕ):ℝ)/(2^t : ℕ) := by
  obtain ⟨C,d,h⟩ := uniform
  refine ⟨C,d,fun P t hv => ⟨h P t hv,fun k => ?_⟩⟩
  exact ⟨law P t hv k,fun test => loss P t hv k test⟩
