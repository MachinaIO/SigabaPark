import Definitions.Def_Foundations_OPRFDHNonceTape

open Foundations Foundations.OPRFDHNonceTape
open SigabaNeo Cslib Cslib.Probability.PMF SigabaNeo.Lattices.Algo OPRFDHTranscript OPRFDHSenderView

theorem solution {V : Type} [Fintype V] (q w t : ℕ) [Fact q.Prime]
    (room : 2*modulus q≤2^w) (a k : ZMod q) (reply : ZMod q → PMF (V × ZMod q)) :
    let K := fun z : (ZMod q)ˣ × ZMod q =>
      (reply (blind a z.1 z.2)).map fun out => (out.1,unblind k out.2 z.1 z.2)
    dist ((nonces q w t).bind K) (ideal a k reply) ≤ (modulus q:ℝ)/2^t ∧
      (machine q w t).cost ≤ SubsetSumCoinTape.budget w t := by
  exact Foundations.OPRFDHNonceTape.joint_distance q w t room a k reply
