import Definitions.Def_Foundations_ThresholdGSWitnessSession

open Foundations Foundations.ThresholdGSWitnessSession
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ROM ThresholdGSWitnessBatch
open Cascade.PacketChain ROMStatefulDriver
variable {σ : Type}

theorem solution (Q w B L : ℕ) (O : Host σ) (js : List Job) (a : Word) (s : σ) (fit : Fits Q w B L O js a s)
    (hin : (encodeTuple [[],store js a]).length ≤ B) :
    (ThresholdGSWitnessBatch.machine Q w B js.length (store js a).length L).runWith O (store js a) s=calls O js a s := by
  exact Foundations.ThresholdGSWitnessSession.execution Q w B L O js a s fit hin
