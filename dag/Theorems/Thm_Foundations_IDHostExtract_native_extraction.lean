import Definitions.Def_Foundations_IDHostExtract

open SigabaNeo Cslib Turing.MultiTapeTM Foundations Foundations.IDHostExtract Foundations.IDHostCircuit

/-- A single closed tape machine for both replays and the extraction postprocessor, with an ordinary public input. -/
theorem Foundations.IDHostExtract.native_extraction (k : Config) (s : IDHostSchedule.Sample k.pass) (p y : W) (fits : (packet k s p y).length ≤ k.cap) :
    (machine k).run (packet k s p y)=k.E.run (IDHostPost.args k.pass.r (saved k s p y)) := by
  sorry
