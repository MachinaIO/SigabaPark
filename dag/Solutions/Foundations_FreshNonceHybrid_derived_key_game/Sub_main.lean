import Definitions.Def_Foundations_FreshNonceHybrid

open Foundations SigabaNeo Cslib Probability.PMF Foundations.FreshNonceHybrid

theorem solution (p : Cipher.Params) (I : Impl Cipher.sig)
    (n : ℕ) (parse : Query → Option (BitString n × List Bool)) (A : Machine 1) (w : List Bool) :
    (uniformOfFintype (BitString n → BitString p.keyLen)).bind (fun f => A.runWith
      (handler parse (fun i => Cipher.enc p I (PRF.funWord (f i)))) w []) =
      A.runWith (handler parse (fun _ => Cipher.cipherLaw p I)) w [] := by
  unfold Machine.runWith
  rw [← pi_uniformOfFintype]
  have h := empty (fun _ : BitString n => uniformOfFintype (BitString p.keyLen))
    parse (fun k => Cipher.enc p I (PRF.funWord k)) (A.machine.runOracle A.time w)
  rw [h]
  congr 1
  apply congrArg (handler parse)
  funext i m
  simp only [Cipher.cipherLaw,uniformWord,BitString.uniformList,PMF.bind_map,Function.comp_def,PRF.funWord,BitString]
