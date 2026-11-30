import Definitions.Def_Foundations_BonehBoyenRootSchedule

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.RootSchedule
open SigabaNeo Cslib
variable {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]

theorem Foundations.BonehBoyen.root_collision_recovery (a β m r m' r' : F) (fresh : (m,r)≠(m',r')) :
    (m+β*r=m'+β*r' → r≠r' ∧ β=(m'-m)/(r-r')) ∧
    (r≠0 → r'≠0 → (m+a)/r=(m'+a)/r' → r≠r' ∧ a=(r*m'-r'*m)/(r'-r)) := by sorry
