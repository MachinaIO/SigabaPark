import Definitions.Def_Foundations_BonehBoyenGraphCipher

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.GraphCipher
open SigabaNeo Cslib PuncturedPoints CipherHybrid

theorem Foundations.BonehBoyen.selective_graph_cipher_endpoint (P : CP) (p : IBE.Params) (C : Selective.Components) (H : ℕ)
    (decode : Word → Option (F P)) (κ : F P) (b : Bool) (A : Machine 3)
    (msgs : ∀ m, IBE.IsMsg p m → Cipher.IsMsg C.cp m) :
    (KDF.challenge (GraphKDF.params P H C.cp.keyLen κ) C.kdf true).bind
      (SelectiveKDF.onTicket (fun _ _ => PMF.pure true) (SelectiveKDF.client P p C decode κ b A)) =
      (world P p C decode κ b A).map some := by sorry
