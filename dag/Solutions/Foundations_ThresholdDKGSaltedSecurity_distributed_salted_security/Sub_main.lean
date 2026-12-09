import Definitions.Def_Foundations_ThresholdDKGSaltedSecurity

open Foundations Foundations.ThresholdDKGSaltedSecurity
open ThresholdDKGSaltedDelivery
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

theorem solution (setup : PMF S) (L : Finset (Fin N)) (w b t n : ℕ) (hw : 2*P≤2^w)
    (hp : 1<P) (hb : 2*q≤2^b) (hd : q≤2^d) (hash : ROM.Params) (s : ROM.State) (ids : List (Dealers h))
    (hg : (Multiplicative.ofAdd g)^q=1) (ε : ℝ)
    (bound : ∀ i : Fin J,
      let E := ThresholdDKGEncryptionHybrid.embed (seed setup)
        (encryptAt enum (enc (draw (d:=d) g keys))) (replaceAt L enum) (plain x enum) 0
        (observe (Multiplicative.ofAdd g) x enum mal (release H g keys x env w b t n hash s ids)) i
      |(E false true).toReal-(E true true).toReal|≤ε) :
    |(actual H g keys x enum mal env w b n hash s ids setup true).toReal-
      (ThresholdDKGDistributedGame.ideal (Multiplicative.ofAdd g) x L enum (enc (draw (d:=d) g keys)) mal setup
        (release H g keys x env w b t n hash s ids) true).toReal|≤
      ids.length*((s.table.length+ids.length:ℕ)*((2:ℝ)^n)⁻¹+(3*(N*d)+N : ℕ)*((q:ℝ)/2^t))+J*ε :=
  Foundations.ThresholdDKGSaltedSecurity.security H g keys x enum mal env setup L w b t n hw hp hb hd hash s ids hg ε bound
