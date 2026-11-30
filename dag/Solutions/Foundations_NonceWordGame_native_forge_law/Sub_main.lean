import Definitions.Def_Foundations_NonceWordGame

open Foundations
open SigabaNeo Cslib NonceWordFilter
open Foundations.NonceWordGame

theorem solution {Y : Type} (p : NonceMAC.Params) (I : Impl NonceMAC.sig) (enc : Y → W)
    (f : W → Args p → Y)
    (sign : ∀ k, k.length=p.keyLen → ∀ v : Args p, NonceMAC.sign p I k v.1.val v.2.val =
      PMF.pure (enc (f k v)))
    (check : ∀ k, k.length=p.keyLen → ∀ (v : Args p) t, NonceMAC.accepts p I k v.1.val t v.2.val =
      PMF.pure (decide (t = enc (f k v)))) (A : Machine 1) :
    let a := adapt (p:=p) enc (A.machine.runOracle A.time (NonceMAC.paramsWord p)) []
    a.IsQueryBounded A.time ∧ NonceMAC.forgeExp p I A = (uniformWord p.keyLen).bind fun k =>
      (evaluate (f k) a).map (score enc (f k)) := by
  exact Foundations.NonceWordGame.law p I enc f sign check A
