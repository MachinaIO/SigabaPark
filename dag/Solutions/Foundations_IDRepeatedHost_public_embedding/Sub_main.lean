import Definitions.Def_Foundations_IDPublicEmbedding

open SigabaNeo Foundations Cslib Foundations.IDRepeatedHost

/-- The local bank and one external verifier exactly preserve every concurrent trace and output. -/
theorem solution {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk sk : W)
    (A : Machine 4) (input : W) :
    A.runWith (publicHost (ordinary p I vk sk) j p I vk) input (mark j (initial r))=
      (A.runWith (host p I vk sk) input (initial r)).map (fun a => (a.1,mark j a.2)) := by
  exact public_coupling j p I vk sk A input
