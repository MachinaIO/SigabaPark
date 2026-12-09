import Definitions.Def_Foundations_SigChallengeIDCaptureTape

open Foundations SigabaNeo SigChallengeIDCaptureTape Cascade.RedLookup

theorem Foundations.SigChallengeID.native_pending_extraction
    (T n : ℕ) (s : ID.GameState) (i : ℕ) (z : W) (hi : i≤T)
    (ht : s.verifiers.length≤T) (hz : z.length≤T)
    (width : ∀ c b, some (c,b) ∈ s.verifiers → c.length≤n) :
    let B := rowBound T n
    let N := packetBound T n
    let req := encodeTuple [unary i,z]
    (machine B T N).run (encodeTuple [unary i,tableWord (rows 0 s.verifiers),z]) =
      PMF.pure ((SigChallengeIDExtraction.pending req s).elim [] (fun p => encodeTuple [p.1,p.2])) := by
  sorry
