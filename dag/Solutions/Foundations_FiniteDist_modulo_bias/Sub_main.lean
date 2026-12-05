import Definitions.Def_Foundations_FiniteDist

open Foundations SigabaNeo Cslib.Probability.PMF FiniteDist

theorem solution (N q : ℕ) [NeZero N] [NeZero q] (p : PMF (Fin N))
    (encode : ZMod q → List Bool) (A : Machine) :
    let U := Cslib.Probability.PMF.uniformOfFintype (Fin N)
    let V := Cslib.Probability.PMF.uniformOfFintype (ZMod q)
    let reduce := fun x : Fin N => (x.val : ZMod q)
    dist (U.map reduce) V ≤ (N % q : ℕ) / (N:ℝ) ∧
    |A.acceptProb ((p.map reduce).map encode) - A.acceptProb (V.map encode)| ≤
      |A.acceptProb (p.map (encode ∘ reduce)) - A.acceptProb (U.map (encode ∘ reduce))| +
        (N % q : ℕ) / (N:ℝ) := by
  dsimp only
  have h := Cslib.Probability.PMF.dist_map_natCast_uniformOfFintype_le N q
  refine ⟨h,?_⟩
  have bound := (machine_bound _ _ encode A).trans h
  have tri := abs_sub_le (A.acceptProb ((p.map (fun x => (x.val : ZMod q))).map encode))
    (A.acceptProb (((Cslib.Probability.PMF.uniformOfFintype (Fin N)).map
      (fun x => (x.val : ZMod q))).map encode))
    (A.acceptProb ((Cslib.Probability.PMF.uniformOfFintype (ZMod q)).map encode))
  simpa only [PMF.map_comp] using (tri.trans (add_le_add le_rfl bound))
