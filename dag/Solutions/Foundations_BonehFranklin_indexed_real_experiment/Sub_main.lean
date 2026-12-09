import Definitions.Def_Foundations_BonehFranklinIndexedSimulator

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.IndexedSimulator
open SigabaNeo Cslib Pairing ROM

theorem solution (P : CP) (p : IBE.Params) (C : Components) (A : Machine 3)
    (a β ρ : Fin P.val.q) (idx : ℕ) (b : Bool)
    (twist : ∀ u v : Fin P.val.q, P.val.smul2 u.val (P.val.smul2 v.val P.val.gen2) =
      P.val.smul2 (u.val*v.val%P.val.q) P.val.gen2)
    (period : ∀ n, P.val.pow P.val.gtGen n = P.val.pow P.val.gtGen (n%P.val.q)) :
    experiment P p C (ticket P a β ρ (a.val*β.val*ρ.val%P.val.q)) idx b A =
      A.runWith (dispatch P p (ticket P a β ρ (a.val*β.val*ρ.val%P.val.q))
        (fun r => P.val.curve.encPoint (P.val.curve.smul a.val (readPoint P.val (P.val.g1 r.val))))
        (fun m => (KDF.eval C.kdfParams C.kdf (P.val.g2 ρ.val) (P.val.encGT
          (P.val.pair (readPoint P.val (P.val.g1 β.val))
            (P.val.smul2 ρ.val (P.val.smul2 a.val P.val.gen2))))).bind
          (fun k => (Cipher.enc C.cipherParams C.cipher k m).map fun ct => encodeTuple [P.val.g2 ρ.val,ct]))
        idx b) (encodeTuple [IBE.paramsWord p,P.val.g2 a.val]) {} := by
  apply Foundations.BonehFranklin.IndexedSimulator.adaptive_real <;> assumption
