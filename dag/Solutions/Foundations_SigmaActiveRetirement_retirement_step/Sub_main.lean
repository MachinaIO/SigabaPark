import Definitions.Def_Foundations_SigmaActiveRetirement

namespace Foundations.SigmaActiveRetirement
open SigabaNeo Cslib SigmaProtocol

theorem _root_.solution (p : ID.Params) (I : Impl ID.sig) (sk : W) (R : Relation) (s : SigmaProtocol.Params)
    (J : Impl SigmaProtocol.sig) (x : R.X) (y : R.Y) (h : Laws p I sk R s J x y) (q : Q) (ss : S) :
    direct p I sk q ss=lowered s (wiOracle R s J x y) q ss := by
  apply exact_step <;> assumption

end Foundations.SigmaActiveRetirement
