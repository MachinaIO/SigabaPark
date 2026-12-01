import Definitions.Def_Foundations_HORSTRawInversion
import Definitions.Def_Foundations_GeneralLamportNativeInversion
/-! # Honest HORST transcripts at an unopened planted coordinate
A fresh challenge replaces one coordinate of the uniform secret table. Once
the adaptive signing message is known, both transcripts agree on the event
that it leaves the planted coordinate unopened. -/
namespace Foundations.HORSTHonestCoupling
open SigabaNeo Cslib MerkleTree GeneralLamport.Native
open HORSTPlantedLayout HORSTPlantedTranscript HORSTPlantedDriver
abbrev W := List Bool

theorem selected (bs : List Bool) (xs ps : List W) (j : ℕ) (x : W)
    (off : bs[j]? ≠ some true) :
    select bs (HORSTManyPaths.openings (xs.set j x) ps)=select bs (HORSTManyPaths.openings xs ps) := by
  induction bs generalizing xs ps j with
  | nil => rfl
  | cons b bs ih =>
    cases xs with
    | nil => rfl
    | cons v vs =>
      cases ps with
      | nil => simp [HORSTManyPaths.openings]
      | cons h hs =>
        cases j with
        | zero => cases b <;> simp_all [select,HORSTManyPaths.openings]
        | succ j => cases b <;> simp [select,HORSTManyPaths.openings] at * <;> apply ih <;> assumption

theorem slot {α β : Type} {n : ℕ} (g : α → β) (t : Fin n → α) (j : Fin n) (x : α) :
    List.ofFn (g ∘ Function.update t j x)=(List.ofFn (g ∘ t)).set j.val (g x) := by
  ext i h1 h2
  by_cases eq : i=j.val
  · subst i;simp
  · simp [List.getElem_set,Function.update_apply,Fin.ext_iff,eq,Ne.symm eq]

noncomputable def trial (a : Config) (q : Params) (j : Position.Idx a) (f mask : W → W) (Ask Forge : Machine)
    (xs ys : List W) (y : W) (event : W → W → Bool) : PMF Bool :=
  (Ask.run (rootAt q f ys)).bind fun m =>
  if (mask m)[j.val]?=some true then PMF.pure false else
    (Forge.run (transcript q f xs ys mask m)).map (event y)

noncomputable def honest (a : Config) (q : Params) (j : Position.Idx a) (f mask : W → W) (Ask Forge : Machine)
    (event : W → W → Bool) (t : Hybrid.Table a) :=
  trial a q j f mask Ask Forge (secrets a t) (List.ofFn (a.f ∘ Hybrid.words a t)) (a.f (Hybrid.words a t j)) event

theorem exchange (a : Config) (q : Params) (j : Position.Idx a) (f mask : W → W) (Ask Forge : Machine)
    (event : W → W → Bool) (t : Hybrid.Table a) (x : Hybrid.Bits a) :
    trial a q j f mask Ask Forge (secrets a t) (images a j (a.f (PRF.funWord x)) t) (a.f (PRF.funWord x)) event =
      honest a q j f mask Ask Forge event (Function.update t j x) := by
  unfold honest
  have ys:=slot (a.f ∘ PRF.funWord) t j x
  have xs:=slot PRF.funWord t j x
  unfold secrets images Hybrid.words
  simp only [Function.comp_apply,Function.update_self]
  change _=trial _ _ _ _ _ _ _ (List.ofFn (PRF.funWord ∘ Function.update t j x))
    (List.ofFn ((a.f ∘ PRF.funWord) ∘ Function.update t j x)) _ _
  rw [ys,xs]
  unfold trial
  apply congrArg (PMF.bind _)
  funext m
  split
  · rfl
  next no =>
    simp only [transcript,selected _ _ _ _ _ no]
    rfl

theorem coupling (a : Config) (q : Params) (j : Position.Idx a) (f mask : W → W) (Ask Forge : Machine)
    (event : W → W → Bool) :
    (Probability.PMF.uniformOfFintype (Hybrid.Bits a)).bind (fun x =>
      (Probability.PMF.uniformOfFintype (Hybrid.Table a)).bind fun t =>
        trial a q j f mask Ask Forge (secrets a t) (images a j (a.f (PRF.funWord x)) t) (a.f (PRF.funWord x)) event)=
    (Probability.PMF.uniformOfFintype (Hybrid.Table a)).bind (honest a q j f mask Ask Forge event) := by
  simp only [exchange]
  rw [PMF.bind_comm]
  exact Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ : Hybrid.Table a => j)
    (fun _ _ => rfl) _
end Foundations.HORSTHonestCoupling
