import Definitions.Def_Foundations_OPRFOneMoreQueries

open Foundations.OPRFOneMoreClient Cslib Cslib.Probability.PMF

theorem Foundations.OPRFOneMoreClient.dhReceiver_reduction {X G Y : Type} [DecidableEq X] [DecidableEq G] [Group G]
    [Fintype G] [Fintype Y] [Nonempty Y] (q : ℕ) [NeZero q] (g : G)
    (A : G → Receiver X G Y) :
    ((uniformOfFintype (Fin q)).bind fun k =>
      (target (uniformOfFintype G) (uniformOfFintype Y) (fun v => v^k.val)
        (compile (A (g^k.val)) {}) {}).map (targetWin (fun v => v^k.val))) =
    ((uniformOfFintype (Fin q)).bind fun k =>
      (source (uniformOfFintype G) (uniformOfFintype Y) (fun v => v^k.val)
        (A (g^k.val)) {} 0).map (sourceWin (fun v => v^k.val))) ∧
    ∀ (k : Fin q) (t : ℕ), Budget (A (g^k.val)) t →
      ∀ r ∈ (target (uniformOfFintype G) (uniformOfFintype Y) (fun v => v^k.val)
        (compile (A (g^k.val)) {}) {}).support,
        (∀ z ∈ r.1, z.1 < r.2.challenges.length) ∧ r.2.challenges.length+r.2.solves ≤ t := by sorry
