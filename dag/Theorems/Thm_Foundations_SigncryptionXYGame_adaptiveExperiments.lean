import Definitions.Def_Foundations_SigncryptionXYGame

open Foundations SigabaNeo Cslib ROM SigncryptionXYGame

/-- Chosen-identity wrappers preserve the ROM signcryption games. Compiled request admission, honest-key selection and full primitive calls preserve ciphertext integrity and both static and forward-secure confidentiality experiments for every clocked attacker with zero statistical loss. -/
theorem Foundations.SigncryptionXYGame.adaptiveExperiments (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation) :
    (∀ A,ci h p i A=ROMSigncryption.ciExp h p i A) ∧
    (∀ forward b A,cca h p i forward b A=ROMSigncryption.ccaExp h p i forward b A) := by sorry
