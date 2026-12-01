import Definitions.Def_Foundations_SigncryptionCrossWire

open Foundations Foundations.SigncryptionCrossWire SigabaNeo Foundations.CSM Foundations.TDFExchange

theorem solution (B : ℕ) (sp pp sk rid vk sid c sig : W)
    (h : ∀ z∈[sp,pp,sk,rid,vk,sid,c,sig],z.length≤B) :
    (router (first B sp pp sk rid).block).run (encodeTuple [vk,sid,c,sig]) =
      PMF.pure (encodeTuple [ver sp rid vk c sig,dec pp sk c,sid]) := by
  exact Foundations.SigncryptionCrossWire.firstLaw B sp pp sk rid vk sid c sig h
