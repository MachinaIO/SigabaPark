import Definitions.Def_Foundations_HORSTPlantedTree

open Foundations Foundations.HORSTPlantedTree SigabaNeo
open Foundations.GeneralLamport.Native (Config)
open Foundations.GeneralLamport.Native
open Foundations.RSAHashStages (route)

theorem solution (a : Config) (pw key priv pub : (List Bool)) (hs : priv.length=RedTable.width a)
    (hp : pub.length=RedTable.width a) :
    (route (layout a) (packet a pw key)).M.run (RedHandler.state (encodeTuple [Signature.paramsWord a.q,pub]) priv [])=
      PMF.pure (encodeTuple [pw,key,pub]) := by
  exact Foundations.HORSTPlantedTree.prepare a pw key priv pub hs hp
