import Definitions.Def_Foundations_IDSessionSpace

open SigabaNeo Cslib Foundations Foundations.IDSessionSpace Foundations.IDHostCircuit

/-- One slot can open only once. A reused slot therefore cannot grow the chronological log, even if the adversary continues to send requests. -/
theorem Foundations.IDSessionSpace.space_invariant {r h : ℕ} (T U : ℕ) (g : W → W → W → Prop) (ch : Fin 4) (q : W) (s : IDSessionResume.State r h)
    (c : IDNamedFork.C h) (inv : Inv T U s) (hq : q.length≤T) :
    Inv T U (IDSessionResume.next g ch q s c).2 := by
  sorry
