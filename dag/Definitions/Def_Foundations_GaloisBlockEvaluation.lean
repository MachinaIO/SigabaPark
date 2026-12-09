import Definitions.Def_Foundations_GaloisHornerTape

namespace Foundations.GaloisBlockEvaluation
open SigabaNeo GaloisBinary GaloisPolynomial GaloisHornerTape

/-- Equation (9.18) in the concrete binary polynomial quotient. -/
noncomputable def series (k : R) : List W → R
  | [] => 0
  | b::bs => decode b * k^(bs.length+1) + series k bs

theorem decoded_fold (key acc : W) (xs : List W) (ha : acc.length=128)
    (hx : ∀ x ∈ xs, x.length=128) :
    decode (fold key acc xs) = decode acc * (decode key)^xs.length + series (decode key) xs := by
  induction xs generalizing acc with
  | nil => simp [fold,series]
  | cons b bs ih =>
    have hb := hx b (by simp)
    have len : (update key acc b).length=128 := by simp [update,product,multiply_length]
    have h : decode (update key acc b) = (decode b + decode acc)*decode key := by
      rw [update,product_law _ _ (by simp [hb])]
      unfold decode
      rw [eval_xor two theta b acc (by omega)]
    change decode (fold key (update key acc b) bs) = _
    rw [ih _ len (by intro z hz; exact hx z (by simp [hz])),h]
    simp [series,pow_succ]; ring

theorem observable (key : W) (xs : List W) (hk : key.length=128) (hx : ∀ x ∈ xs, x.length=128) :
    ((machine xs.length).run (encodeTuple [key,xs.flatten])).map decode =
      PMF.pure (series (decode key) xs) := by
  rw [law key xs hk hx,PMF.pure_map,decoded_fold _ _ _ (List.length_replicate ..) hx]
  rw [show decode (List.replicate 128 false) = 0 from eval_zeros theta 128,zero_mul,zero_add]

end Foundations.GaloisBlockEvaluation
