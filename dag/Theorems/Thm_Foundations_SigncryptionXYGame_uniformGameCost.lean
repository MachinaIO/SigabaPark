import Definitions.Def_Foundations_SigncryptionXYGame

open Foundations SigabaNeo Cslib ROM Signcryption SigncryptionXYMachine SigncryptionXYGame

/-- Uniform cost for the chosen-identity wrapper width used in the signcryption ROM experiments. One polynomial before all parameters bounds both roles in the public encoding, component descriptions and adversary clock. -/
theorem Foundations.SigncryptionXYGame.uniformGameCost : ∃ K d : ℕ,∀ (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (T : ℕ) (enc : Bool), (wrapper p i enc (width p i T)).cost ≤
      K*(T+(paramsWord p).length+(i.machine Alg.keyGen).cost+(i.machine Alg.enc).cost+
        (i.machine Alg.dec).cost+1)^d := by sorry
