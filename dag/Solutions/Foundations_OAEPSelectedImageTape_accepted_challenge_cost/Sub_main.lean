import Definitions.Def_Foundations_OAEPSelectedImageTape
namespace Foundations.OAEPSelectedImageTape
open SigabaNeo SigabaNeo.Tape Cslib Turing ROM OAEPGuardedGame OAEPImageSampler
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot GlueP MerkleBounds
theorem _root_.solution : ∃ C e : ℕ,∀ D N,(machine D N).cost≤C*(1+D.t.secBits+TDF.cost D.impl+N)^e := by
  exact OAEPSelectedImageTape.uniform 
end Foundations.OAEPSelectedImageTape
