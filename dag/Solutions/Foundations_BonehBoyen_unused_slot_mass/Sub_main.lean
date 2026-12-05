import Definitions.Def_Foundations_BonehBoyenUnusedSlots

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.UnusedSlots
open SigabaNeo Cslib AdaptiveForgery OnlineSchedule
open scoped ENNReal

theorem solution {F : Type} (μ : PMF F) (p : Signature.Params) (Q : ℕ)
    (ans : Word → F → Word) (guess : Word × Journal → F) (A : Machine 1) (input : Word)
    (z : Word × Journal) :
    ((draws μ Q).bind (fun xs => A.runWith (queue p ans) input ([],xs))).toOuterMeasure
        {t | (t.1,t.2.1)=z ∧ guess z∉t.2.2} =
      (A.runWith (oracle p Q (fun w => μ.map (ans w))) input []) z *
        (μ.toOuterMeasure {x | x≠guess z})^(Q-z.2.length) :=
  Foundations.BonehBoyen.UnusedSlots.adaptive μ p Q ans guess A input z
