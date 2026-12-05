import Definitions.Def_Foundations_ThresholdDKGSaltedDelivery

open Foundations Foundations.ThresholdDKGSaltedDelivery
open SigabaNeo Cslib Cslib.Probability Cslib.Probability.PMF ROM
open ThresholdVESSDistributed ThresholdDKGDistributedGame ThresholdDKGTranscript
open ThresholdFeldmanSharing ThresholdElGamalFull
open ThresholdDKGPublicSim (Vec)
open scoped ENNReal
variable {q P N k d h J : ℕ} [Fact q.Prime] [NeZero P] {S : Type}
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] [Fintype (Additive H)] [DecidableEq (Additive H)]
variable (g : (Additive H)) (keys : S → Fin N → (Additive H)) (x : Fin N → ZMod q) (enum : Fin J ≃ Dealers h × Fin N)
variable (mal : S → Vec q k)
variable (env : Environment q N k d h S (Additive H))

/-- Substitution of the public oracle simulator for the honest dealer proofs in a distributed DKG transcript bounds the complete observer advantage. -/
theorem Foundations.ThresholdDKGSaltedDelivery.distributed_rom_substitution (setup : PMF S) (L : Finset (Fin N)) (w b t n : ℕ) (hw : 2*P≤2^w)
    (hp : 1<P) (hb : 2*q≤2^b) (hd : q≤2^d) (hash : ROM.Params) (s : ROM.State) (ids : List (Dealers h)) :
    CloseTo (actual H g keys x enum mal env w b n hash s ids setup)
      (ThresholdDKGDistributedGame.real (Multiplicative.ofAdd g) x L enum (ThresholdDKGTranscript.enc (draw (d:=d) g keys)) mal setup
        (release H g keys x env w b t n hash s ids))
      (ids.length*((s.table.length+ids.length:ℕ)*((2:ℝ≥0∞)^n)⁻¹+(3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t))) := by
  sorry
