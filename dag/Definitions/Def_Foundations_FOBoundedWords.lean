import Definitions.Def_Foundations_FOPublicImageList
/-! # The full bounded bit-string domain of FO
Every raw query of an admissible length receives a value. The encoding
is the identity on words, and queries above the cap are rejected. -/
namespace Foundations.FOBoundedWords
open SigabaNeo Cslib Probability ROM FOImageMachineLaw
open scoped ENNReal
abbrev Domain (p : ROM.Params) := {w : Word // w.length≤p.maxInput}
def index (p : ROM.Params) (w : Domain p) : Σ n : Fin (p.maxInput+1),Fin n.val → Bool :=
  ⟨⟨w.val.length,Nat.lt_succ_of_le w.property⟩,w.val.get⟩
instance (p : ROM.Params) : Finite (Domain p) :=
  Finite.of_injective (index p) (by
    intro a b e
    have same := congrArg (fun v : Σ n : Fin (p.maxInput+1),Fin n.val → Bool => List.ofFn v.2) e
    exact Subtype.ext (by simpa [index] using same))
noncomputable instance (p : ROM.Params) : Fintype (Domain p) := Fintype.ofFinite _
def parse (p : ROM.Params) (x : Word) : Option (Domain p) :=
  if h : x.length≤p.maxInput then some ⟨x,h⟩ else none
def code (p : ROM.Params) : Domain p ↪ Word := ⟨Subtype.val,Subtype.val_injective⟩

theorem risk (p : ROM.Params) (E : Domain p → Word → Word) (D : Word → Option (Domain p))
    (correct : ∀ m r,D (FORealChallenge.encryption p E m r)=some m)
    (x : Domain p) (A : Machine 2) (view : Word → Word) (ε : ℝ≥0∞)
    (spread : ∀ m c,(uniformWord p.outLen).toOuterMeasure {r | E m r=c}≤ε)
    (Q : ℕ) (budget : ∀ c,(A.machine.runOracle A.time (view c)).IsCostBounded (Sum.elim (fun _ => 0) price) Q) :
    let P := fun c => FOQueryEvent.observe x.val (A.machine.runOracle A.time (view c))
    let μ := PMF.uniformOfFintype (FORealChallenge.Bits p)
    let enc := FORealChallenge.encryption p E
    let ideal := μ.bind fun r =>
      (ProbOracleComp.runWith (FOPublicImageList.host μ enc (enc x r) (parse p) List.ofFn)
        (P (enc x r)) (FOPublicImageList.singleton x r)).map (fun z => z.1.2)
    CloseTo ((FORealChallenge.realGame p (code p) E D (parse p) x P).map Prod.snd) ideal (Q*ε) := by
  apply FOPublicImageList.hidden_query p (code p) (fun m => m.property) E D correct (parse p) x A view ε _ Q budget
  intro m c
  have h := spread m c
  change ((PMF.uniformOfFintype (Fin p.outLen → Bool)).map List.ofFn).toOuterMeasure _≤ε at h
  rw [PMF.toOuterMeasure_map_apply] at h
  exact h
end Foundations.FOBoundedWords
