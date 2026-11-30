import Definitions.Def_Foundations_PRFOutputBlocks
import Definitions.Def_Foundations_Impl_StreamCipher
import CslibFrontier.Foundations.Data.BitString.Basic

/-! # Deterministic counter mode in the random-function game
Boneh–Shoup §4.4.4.1, pp. 138–139. Binary counters start at zero. A single
encryption masks the message with the concatenated PRF outputs; the same
operation decrypts. For a message fitting within the generated stream, the
ideal-function ciphertext law is exactly uniform at the message length.
-/
namespace Foundations.DeterministicCounter
open Cslib SigabaNeo

def counters (n t : ℕ) (ht : t ≤ 2^n) : Fin t ↪ (Fin n → Bool) :=
  (Fin.castLEEmb ht).trans (BitString.equivFin n).symm.toEmbedding

noncomputable def oneTime (p : PRF.Params) (t : ℕ) (ht : t ≤ 2^p.inLen) (m : List Bool)
    (law : PMF (List Bool → PMF (List Bool))) : PMF (List Bool) :=
  (law.bind fun g => PRFOutputBlocks.collect p g (PRFOutputBlocks.points (counters p.inLen t ht))).map
    (OTP.xorWord m)

theorem ideal_oneTime (p : PRF.Params) (t : ℕ) (ht : t ≤ 2^p.inLen) (m : List Bool)
    (hm : m.length ≤ t*p.outLen) :
    oneTime p t ht m (PRF.idealFun p) = uniformWord m.length := by
  rw [oneTime,PRFOutputBlocks.ideal_uniform,← PMF.bind_pure_comp]
  exact StreamCipher.uniformWord_bind_xorWord _ m hm

end Foundations.DeterministicCounter
