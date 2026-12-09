import Definitions.Def_Foundations_BonehFranklin

open Foundations Foundations.BonehFranklin

theorem solution (g : Pairing.Params) (p : IBE.Params) (pub : Bool) (i : ROM.Word)
    (s : ROM.State) (hi : IBE.IsId p i) :
    (∀ y, s.table.lookup i = some y →
      hashPoint g p pub i s = PMF.pure (y,ROM.record pub s i)) ∧
    (s.table.lookup i = none →
      hashPoint g p pub i s = ((Pairing.scalar g).map g.g1).map
        (fun y => (y,ROM.program (ROM.record pub s i) i y))) := by
  constructor
  · intro y hy
    cases pub <;> simp [hashPoint,hi,Cslib.memoize_of_some _ _ _ _ hy,ROM.record]
  · intro hy
    cases pub <;> simp [hashPoint,hi,Cslib.memoize_of_none _ _ _ hy,ROM.record,
      ROM.program,PMF.map,PMF.bind_bind,Function.comp_def]
