import Definitions.Def_Foundations_FOScalarROM

namespace Foundations.FOScalarROM
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Probability.PMF ROM


theorem _root_.solution (p : ROM.Params) (x : Word) (hx : x.length ≤ p.maxInput) (f : Word → ZMod 3) :
    (hash p true x empty).map (fun r => f r.1) ≠ uniformOfFintype (ZMod 3) := by
  exact no_ternary p x hx f

end Foundations.FOScalarROM
