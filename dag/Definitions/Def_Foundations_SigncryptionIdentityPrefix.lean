import Definitions.Def_Foundations_SigncryptionPreloadedGames

/-! # Factoring the chosen-identity ROM games at the first legal selection
Before selection the adversary can advance the shared random oracle and
its private coins. All other rejected calls return the empty word. At the
first valid pair the continuation receives both public keys and the entire
prior hash state, and in the forward game also the sender's secret key. -/
namespace Foundations.SigncryptionIdentityPrefix
open SigabaNeo Cslib ROM Signcryption SigncryptionAdaptiveSelection
variable {n : ℕ} {α : Type}

noncomputable def beforeSelection (p : Signcryption.Params) (channel : Fin n → Fin 5) (forward : Bool)
    (keys : Pair) (h : ROM.Params) (post : Client n α → Joint → PMF (α × Joint)) :
    Client n α → ROM.State → PMF (α × Joint)
  | .pure z,r => PMF.pure (z,{},r)
  | .liftBind (.inl b) k,r => (ProbComp.unifOracle b).bind fun z => beforeSelection p channel forward keys h post (k z) r
  | .liftBind (.inr (o,w)) k,r =>
    Fin.lastCases ((ROM.hash h true w r).bind fun z => beforeSelection p channel forward keys h post (k z.1) z.2)
      (fun op => match selected p (channel op,w) {} with
        | none => beforeSelection p channel forward keys h post (k []) r
        | some ids =>
          let z := install forward ids keys ({},r)
          post (k z.1) z.2) o

theorem denied (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (cca forward bit : Bool) (q : Fin 5 × Word) (r : ROM.State)
    (no : selected p q {}=none) :
    ROMSigncryption.handler h p i cca forward bit q ({},r)=PMF.pure ([],{},r) := by
  by_cases op : q.1=selectOp
  · simp only [selected,op,if_true] at no
    simp only [ROMSigncryption.handler,op,if_true]
    split <;> (try split_ifs at *) <;> simp_all
  · simp [ROMSigncryption.handler,op]

theorem factor (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (channel : Fin n → Fin 5) (cca forward bit : Bool) (keys : Pair) (C : Client n α) (r : ROM.State) :
    let O := ordinary h p i channel cca forward bit
    preload O p channel forward keys C ({},r)=beforeSelection p channel forward keys h (ProbOracleComp.runWith O) C r := by
  intro O
  induction C generalizing r with
  | pure z => rfl
  | liftBind q k ih =>
    cases q with
    | inl b =>
      simp only [preload,beforeSelection];simp_rw [ih]
    | inr q =>
      obtain ⟨op,w⟩ := q
      induction op using Fin.lastCases with
      | last =>
        simp only [preload,accepts,Fin.lastCases_last,beforeSelection,O,ordinary,liftGame,PMF.bind_map]
        apply congrArg (PMF.bind _)
        funext z
        exact ih _ _
      | cast op =>
        rw [preload]
        cases eq : selected p (channel op,w) {} with
        | none =>
          simp [preload,beforeSelection,accepts,eq,O,ordinary,denied h p i cca forward bit _ r eq,ih]
        | some ids => simp [preload,beforeSelection,accepts,eq]

theorem cca (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation) (M : Machine)
    (kg : i.machine Alg.keyGen=ReceiverDHReduction.machine M) (forward bit : Bool) (A : Machine 6) :
    ROMSigncryption.ccaExp h p i forward bit A=(pairs (SigncryptionPreloadedGames.closedKeys p M)).bind
      (fun keys => beforeSelection p id forward keys h (ProbOracleComp.runWith (ordinary h p i id true forward bit))
        (A.machine.runOracle A.time (paramsWord p)) empty) := by
  rw [←(SigncryptionPreloadedGames.nativeGames h p i M kg).2 forward bit A]
  exact congrArg (PMF.bind _) (funext fun keys => factor ..)
end Foundations.SigncryptionIdentityPrefix
