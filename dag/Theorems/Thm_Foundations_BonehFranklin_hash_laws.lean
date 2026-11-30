import Definitions.Def_Foundations_BonehFranklin

open Foundations Foundations.BonehFranklin

theorem Foundations.BonehFranklin.hash_laws (g : Pairing.Params) (p : IBE.Params) (pub : Bool) (i : ROM.Word)
    (s : ROM.State) (hi : IBE.IsId p i) :
    (∀ y, s.table.lookup i = some y →
      hashPoint g p pub i s = PMF.pure (y,ROM.record pub s i)) ∧
    (s.table.lookup i = none →
      hashPoint g p pub i s = ((Pairing.scalar g).map g.g1).map
        (fun y => (y,ROM.program (ROM.record pub s i) i y))) := by sorry
