import Definitions.Def_Foundations_FDHPortInstall

open Foundations SigabaNeo Cslib ROM FDHDynamicSlot FDHPortInstall

/-- The native TDF challenge input initializes the full inversion state, including the public key, challenge image, guessed pivot and unary free-slot count. -/
theorem solution (sp tp pk y : Word) (j N B : ℕ) (fit : (encodeTuple [tp,pk,y]).length≤B) :
    (machine sp j N B).run (encodeTuple [tp,pk,y]) =
    PMF.pure (FDHCacheController.record (encodeTuple [sp,pk]) y N (.waiting j,empty)) := by
  exact FDHPortInstall.run sp tp pk y j N B fit
