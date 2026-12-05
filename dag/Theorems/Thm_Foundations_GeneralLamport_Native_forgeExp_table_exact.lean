import Definitions.Def_Foundations_GeneralLamportNativeGame

open SigabaNeo Foundations Foundations.GeneralLamport.Native

theorem Foundations.GeneralLamport.Native.forgeExp_table_exact :
    ∀ (a : Config) (A : Machine 1),
      (Signature.forgeExp a.q a.impl (some 1) A).map (outcomeBit a.q) =
      (uniformWord a.p.keyLen).bind (fun k => tableGame a A (a.entries k)) := by
  sorry
