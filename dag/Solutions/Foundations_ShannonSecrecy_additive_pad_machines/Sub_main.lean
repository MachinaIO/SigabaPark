import Definitions.Def_Foundations_AdditivePad_Machines

open SigabaNeo Foundations Foundations.AdditivePad Cslib

theorem solution  : ∃ K : ℕ, ∀ (n : ℕ) [NeZero n], ∃ E D : Machine,
    E.cost + D.cost ≤ K*(width n+1)^4 ∧
    (∀ k m : ZMod n, E.run (word n k.val ++ word n m.val) = PMF.pure (word n (k+m).val) ∧
      D.run (word n k.val ++ word n (k+m).val) = PMF.pure (word n m.val)) ∧
    ShannonSecrecy.Perfect (fun m : ZMod n => (Probability.PMF.uniformOfFintype (ZMod n)).bind
      fun k => E.run (word n k.val ++ word n m.val)) := by
  refine ⟨2*(8018*20^4+1038*3^42*63000^2), ?_⟩
  intro n _
  have hn := NeZero.pos n
  have enc (k m : ZMod n) : (k.val * multiplier n false + m.val) % n = (k+m).val := by
    by_cases h : n = 1
    · subst n; simp [multiplier,ZMod.val_add,Nat.mod_one]
    · simp [multiplier,Nat.mod_eq_of_lt (show 1 < n by omega),ZMod.val_add]
  refine ⟨machine n false,machine n true,?_,?_,?_⟩
  · simpa only [two_mul,Nat.add_mul] using Nat.add_le_add (cost n false) (cost n true)
  · intro k m
    constructor
    · rw [run_machine _ hn _ _ _ k.val_lt m.val_lt]
      rw [enc]
    · rw [run_machine _ hn _ _ _ k.val_lt (k+m).val_lt]
      simp only [multiplier,ite_true]
      have h : ((k.val*(n-1)+(k+m).val)%n) = m.val := by
        rw [← ZMod.val_natCast]
        congr 1
        push_cast
        rw [DLHashM.cast_qm1' n hn]
        simp [ZMod.natCast_zmod_val]
      rw [h]
  · have law (m : ZMod n) : ((Probability.PMF.uniformOfFintype (ZMod n)).bind
        fun k => (machine n false).run (word n k.val ++ word n m.val)) =
        (Probability.PMF.uniformOfFintype (ZMod n)).map (fun k => word n k.val) := by
      simp_rw [run_machine _ hn _ _ _ (ZMod.val_lt _) m.val_lt]
      simp_rw [enc]
      change ((Probability.PMF.uniformOfFintype (ZMod n)).map
        ((fun k : ZMod n => word n k.val) ∘ (Equiv.addRight m))) = _
      rw [← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv]
    exact fun m m' => (law m).trans (law m').symm
