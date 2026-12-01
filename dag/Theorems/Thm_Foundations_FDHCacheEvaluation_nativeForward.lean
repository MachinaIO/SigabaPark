import Definitions.Def_Foundations_FDHCacheEvaluation

open Foundations SigabaNeo Cslib ROM FDHDynamicSlot FDHCacheEvaluation

/-- Lookup selects the cached root on a hit and the sampled root on a miss, then the compiled machine runs the public TDP evaluator with the generated key from its input. -/
theorem Foundations.FDHCacheEvaluation.nativeForward (tp sp pk y : Word) (B : ℕ) (M : Machine) (q : Word) (s : Store) (v : Word)
    (fit : (row q (encodeTuple [sp,pk]) y s v).length≤B) :
    let r := row q (encodeTuple [sp,pk]) y s v
    let x := rootFor q s v
    (machine tp B M).run r=(M.run (encodeTuple [tp,pk,x])).map (fun w =>
      encodeTuple [StreamCipher.dec1 w,encodeTuple [x,r]]) := by sorry
