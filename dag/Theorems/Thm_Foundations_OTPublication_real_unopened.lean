import Definitions.Def_Foundations_OTPublicationEnd

open SigabaNeo Cslib Foundations Foundations.OTPublication Foundations.AdaptiveOTSessions Foundations.PRFOutputBlocks
open scoped ENNReal

/-- A bounded adversary viewing the published PRF-keyed ciphertexts and every other item key distinguishes equal-length messages with advantage at most the sum of two PRF losses and one encryption loss. -/
theorem Foundations.OTPublication.real_unopened (s : ℕ) (r : PRF.Params) (F : Impl PRF.sig) {n : ℕ}
    (e : Fin (n+1) ↪ (Fin r.inLen → Bool)) (hf : PRF.WellFormed r F) (hs : PRF.Secure r F)
    (gate : 2^s*Reduction.factor s r (n+1) e≤2^r.secBits)
    (p : Cipher.Params) (I : Impl AE.sig) (hw : r.outLen=p.keyLen)
    (hc : Cipher.SemanticallySecure p (cipher I)) (ms : Fin n → OTPublication.W) (m v : OTPublication.W)
    (hm : Cipher.IsMsg p m) (hv : Cipher.IsMsg p v) (hl : m.length=v.length)
    (L : ℕ) (hL : m.length≤L) (hms : ∀ i, (ms i).length≤L) (A : Machine) :
    let real := fun z => distribution p I (items (Fin.cons z ms)) (disclosed n) (keyTable r F e)
    let T := (I.machine AE.Alg.enc).time
    let B := (reorder (orderSize n p.keyLen T) (n*(2*p.keyLen+1))).andThenLin A
    |A.acceptProb (real m)-A.acceptProb (real v)| ≤ 2*prfLoss s n L r p I A +
      Real.sqrt ((CipherFixedQuery.factor (cipher I) m.length : ℝ)*
        (testBudget T (sideBound n p.keyLen T)*B.cost)/2^p.secBits) := by
  sorry
