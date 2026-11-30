import Definitions.Def_Foundations_EncryptThenSignOutput

open Foundations Foundations.EncryptThenSignOutput SigabaNeo Foundations.TDFExchange

theorem Foundations.EncryptThenSignOutput.strict_forgery (b : ℕ) (rid w : W) (hr : rid.length≤b) (hw : w.length≤b) :
    (router (route b rid).block).run w=PMF.pure (extract rid w) := by
  sorry
