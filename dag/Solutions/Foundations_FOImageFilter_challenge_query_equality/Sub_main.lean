import Definitions.Def_Foundations_FOImageFilter

namespace Foundations.FOImageFilter
open SigabaNeo Cslib ROM


theorem _root_.solution (p : ROM.Params) (E : Enc) (x y c input : Word) (valid : x.length≤p.maxInput) (A : Machine 2) :
    let N := filter p E c (hash p true)
    prob (A.runWith N input ([],empty)) (fun r => x∈r.2.2.publicLog) =
      prob (A.runWith N input ([],install empty x y)) (fun r => x∈r.2.2.publicLog) := by
  exact unplant p E x y c input valid A

end Foundations.FOImageFilter
