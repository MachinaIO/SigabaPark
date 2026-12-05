import Definitions.Def_Foundations_PKEAuthenticatedHeader

open SigabaNeo Cslib Foundations Foundations.PKE Foundations.PKE.AuthenticatedHeader
open scoped ENNReal

theorem solution (p src : PKE.Params) (I : Impl PKE.sig) {pk sk d m : Word} (hc : Correct src I)
    (hk : (pk,sk) ∈ (keyGen src I).support) (hs : IsMsg src (pack d m)) (hm : IsMsg p m) :
    (enc src I pk (pack d m)).bind (fun c => decrypt p src I d sk c) = PMF.pure (encResult (some m)) := by
  exact Foundations.PKE.AuthenticatedHeader.correct p src I hc hk hs hm
