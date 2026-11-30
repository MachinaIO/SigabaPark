import Definitions.Def_Foundations_StreamCipher_Reduction
import Definitions.Def_Foundations_StreamCipher_Post

open SigabaNeo Foundations

/-- **A handler kit of the stream-cipher reduction with a uniformly polynomial reduction factor.**
Unlike `Foundations.StreamCipher.handlerKit_exists` (a kit chosen after all parameters, with
unconstrained halting constants, so its `redFactor` is unconstrained), the constants `c d` come
first: for all `λ λ' ℓ L` there is a kit whose reduction factor (both bits, with the fixed
post-processor `postKit`) is at most `c · (λ + λ' + ℓ + L + 1)^d`.

Non-vacuity: for fixed `c, d`, the security condition of `Foundations.StreamCipher.secure`,
`2^(λ+2) · (redFactor K postKit false + redFactor K postKit true) ≤ 2^λ'`, follows from
`2^(λ+2) · 2c · (λ + λ' + ℓ + L + 1)^d ≤ 2^λ'`, which holds for every fixed `λ, ℓ, L` and all
large enough `λ'`. -/
theorem Foundations.StreamCipher.handlerKit_uniform :
    ∃ c d : ℕ, ∀ secBits secBits' seedLen outLen : ℕ, ∃ (m : ℕ)
      (K : StreamCipher.HandlerKit (StreamCipher.params secBits seedLen outLen)
        (StreamCipher.prgParams secBits' seedLen outLen) m),
      ∀ b : Bool, StreamCipher.redFactor K StreamCipher.postKit b ≤
        c * (secBits + secBits' + seedLen + outLen + 1) ^ d := by
  sorry
