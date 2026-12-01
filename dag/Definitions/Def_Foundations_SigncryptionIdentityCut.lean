import Definitions.Def_Foundations_SigncryptionIdentityPrefix

/-! # Joint law of the identity choice, stopped continuation and ROM table
The stopped prefix is independent of both DH key pairs. It can be sampled
first, even for adversaries that select their identities after arbitrarily
many public hash calls. A run which never selects identities terminates
with its actual output and accumulated table. -/
namespace Foundations.SigncryptionIdentityCut
open SigabaNeo Cslib ROM Signcryption SigncryptionAdaptiveSelection SigncryptionIdentityPrefix
variable {n : ℕ} {α : Type}
abbrev Stop (n : ℕ) (α : Type) := (α ⊕ ((Word × Word) × (Word → Client n α))) × ROM.State

noncomputable def stop (p : Signcryption.Params) (channel : Fin n → Fin 5) (h : ROM.Params) :
    Client n α → ROM.State → PMF (Stop n α)
  | .pure z,r => PMF.pure (.inl z,r)
  | .liftBind (.inl b) k,r => (ProbComp.unifOracle b).bind fun z => stop p channel h (k z) r
  | .liftBind (.inr (o,w)) k,r =>
    Fin.lastCases ((ROM.hash h true w r).bind fun z => stop p channel h (k z.1) z.2)
      (fun op => match selected p (channel op,w) {} with
        | none => stop p channel h (k []) r
        | some ids => PMF.pure (.inr (ids,k),r)) o

noncomputable def resume (forward : Bool) (keys : Pair) (post : Client n α → Joint → PMF (α × Joint))
    (s : Stop n α) : PMF (α × Joint) :=
  match s.1 with
  | .inl z => PMF.pure (z,{},s.2)
  | .inr (ids,k) =>
    let z := install forward ids keys ({},s.2)
    post (k z.1) z.2

theorem splitRun (p : Signcryption.Params) (channel : Fin n → Fin 5) (h : ROM.Params)
    (forward : Bool) (keys : Pair) (post : Client n α → Joint → PMF (α × Joint)) (C : Client n α) (r : ROM.State) :
    beforeSelection p channel forward keys h post C r =
      (stop p channel h C r).bind (resume forward keys post) := by
  induction C generalizing r with
  | pure z => simp [beforeSelection,stop,resume]
  | liftBind q k ih =>
    cases q with
    | inl b => simp only [beforeSelection,stop,PMF.bind_bind];simp_rw [ih]
    | inr q =>
      obtain ⟨op,w⟩ := q
      induction op using Fin.lastCases with
      | last => rw [beforeSelection,stop];simp only [Fin.lastCases_last,PMF.bind_bind];simp_rw [ih]
      | cast op =>
        rw [beforeSelection,stop]
        cases eq : selected p (channel op,w) {} <;> simp [eq,resume,ih]

theorem keyExchange (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (M : Machine) (kg : i.machine Alg.keyGen=ReceiverDHReduction.machine M)
    (channel : Fin n → Fin 5) (cca forward bit : Bool) (C : Client n α) :
    ProbOracleComp.runWith (ordinary h p i channel cca forward bit) C ({},empty) =
      (stop p channel h C empty).bind fun s => (pairs (SigncryptionPreloadedGames.closedKeys p M)).bind fun keys =>
        resume forward keys (ProbOracleComp.runWith (ordinary h p i channel cca forward bit)) s := by
  rw [←exchange h p i _ (SigncryptionPreloadedGames.closed h p i M kg)]
  simp_rw [factor,splitRun]
  rw [PMF.bind_comm]
end Foundations.SigncryptionIdentityCut
