import Definitions.Def_Foundations_FreshNonceHybrid

open Foundations SigabaNeo Cslib Probability.PMF Foundations.FreshNonceHybrid

theorem Foundations.FreshNonceHybrid.derived_key_game (p : Cipher.Params) (I : Impl Cipher.sig)
    (n : ℕ) (parse : Query → Option (BitString n × List Bool)) (A : Machine 1) (w : List Bool) :
    (uniformOfFintype (BitString n → BitString p.keyLen)).bind (fun f => A.runWith
      (handler parse (fun i => Cipher.enc p I (PRF.funWord (f i)))) w []) =
      A.runWith (handler parse (fun _ => Cipher.cipherLaw p I)) w [] := by
  sorry
