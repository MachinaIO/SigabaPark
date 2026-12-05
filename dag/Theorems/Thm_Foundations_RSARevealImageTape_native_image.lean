import Definitions.Def_Foundations_RSARevealImageTape

open Foundations Foundations.RSARevealImageTape SigabaNeo SigabaNeo.Lattices.Algo

theorem Foundations.RSARevealImageTape.native_image (w e n z u : ℕ) (hn : 1<n) (hnw : n<2^w) (hz : z<n) (hu : u<n) :
    (machine w e).run (input w n z u)=PMF.pure (encodeTuple [toBits w (u*z^e%n)]) := by
  sorry
