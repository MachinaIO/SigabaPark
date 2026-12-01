import Definitions.Def_Foundations_GaloisLaneSecurity

open Foundations
open SigabaNeo Cslib Probability.PMF GaloisLengths GaloisPolynomial GaloisBlockQueries GaloisConcreteField GaloisHashedIV GaloisVariableTranscript GaloisLaneCoupling
open Foundations.GaloisLaneSecurity

theorem solution {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q : ℕ) (E : History t → Prop) :
    let r := keyed u hw ask q (uniformOfFintype _)
    let i := independent u hw ask q
    |prob r (fun z => E z.1)-prob i (fun z => E z.1)| ≤ prob i (fun z => z.2=false) := by
  exact GaloisLaneSecurity.distance u hw ask q E
