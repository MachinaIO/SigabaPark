import Definitions.Def_Foundations_OAEPImageJournal

namespace Foundations.OAEPImageJournal
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM GGMHM GlueP
open OAEPGuardedGame OAEPImageSampler
open MerkleBounds


theorem _root_.solution : ∃ K d : ℕ,∀ D n,(service D n).cost≤K*(1+n+D.t.secBits+TDF.cost D.impl)^d := by
  exact uniform

end Foundations.OAEPImageJournal
