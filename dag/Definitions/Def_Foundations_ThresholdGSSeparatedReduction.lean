import Definitions.Def_Foundations_ThresholdGSHashRepair
import Definitions.Def_Foundations_ThresholdGSProgrammedTransfer

/-! # Separating the ordinary strong challenger from the share-proof simulator
The reducer keeps private state only for reconstructing accepted shares. Its
external challenger enforces the AD blacklist, validates ciphertexts and
implements all of its own hash calls with the fixed table. -/
namespace Foundations.ThresholdGSSeparatedReduction
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSSharedStrong ThresholdElGamalFull
open ThresholdGSProgrammedReconstruction Cslib.Crypto.Protocols.SecretSharing Probability
open scoped ENNReal
variable {G S : Type} [CommGroup G] {q N : ℕ} [Fact q.Prime]

noncomputable def fixed (H : Word → Word) (x : Word) (s : S) := PMF.pure (H x,s)

theorem evalFixed {α : Type} (H : Word → Word) (P : Hash α) (s : S) :
    ProbOracleComp.runWith (fixed H) P s=(evalH H P).map (fun a => (a,s)) := by
  have ok : ThresholdGSOracleSynchronization.Faithful H (fixed H) (fun t : S => t=s) := by
    intro x t eq r hr;rw [(PMF.mem_support_pure_iff ..).mp hr];exact ⟨rfl,eq⟩
  obtain ⟨eq,mem⟩ := ThresholdGSOracleSynchronization.hashes H (fixed H) _ ok P s rfl
  rw [←eq,PMF.map_comp,←PMF.map_id (ProbOracleComp.runWith (fixed H) P s)] 
  rw [PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  intro r hr
  exact Prod.ext rfl (mem r hr)

noncomputable def external (I : Suite G q) (H : Word → Word) (g pk : G) (bit : Bool) (decrypt : G → G)
    (z : Query G) (st : Finset Word × S) :=
  (host I H g pk bit none (fun v => pure (some (decrypt v))) z st.1).map fun r => (r.1,r.2,st.2)

theorem externalLaw (I : Suite G q) (H : Word → Word) (g pk : G) (bit : Bool) (decrypt : G → G) :
    ordinary I (fixed (S:=S) H) g pk bit decrypt=external I H g pk bit decrypt := by
  funext z st
  rcases st with ⟨ban,s⟩
  cases z with
  | inl x => simp [ordinary,external,host,fixed]
  | inr z => cases z with
    | inl ms =>
      rcases ms with ⟨m,m',d⟩
      by_cases eq : m.length=m'.length <;> simp [ordinary,external,host,eq,evalFixed,PMF.map_comp,Function.comp_def]
    | inr cd =>
      rcases cd with ⟨ct,d⟩
      by_cases blocked : d∈ban
      · simp [ordinary,external,host,blocked]
      · simp only [ordinary,external,host,blocked,ite_false,evalFixed,PMF.map_comp,PMF.map_bind,←PMF.bind_pure_comp]
        simp only [PMF.bind_bind,Function.comp_def,PMF.pure_bind]
        apply congrArg (PMF.bind _)
        funext b;cases b <;> simp [Function.comp_def,evalH,OracleComp.evalWith]
        erw [PMF.pure_map,PMF.pure_bind]

noncomputable def strong (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (code : G ↪ Word) (issue : Word → StateT S PMF Word) (I : Suite G q)
    (H : Word → Word) (g : G) (bit : Bool) (A : Adv q L G) (start : S) := do
  let a ← Probability.PMF.uniformOfFintype (ZMod q)
  let pk := power g a
  let r ← Probability.PMF.uniformOfFintype (Shamir.Randomness p)
  let c := fun j : L => Shamir.share p r 0 j
  ProbOracleComp.runWith (expand (external I H g pk bit (fun v => power v a))
    (fun v w => reconstruct p L code issue g pk v w c))
    (A pk (publicShares p L g pk c) c) (∅,start)

theorem separates (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (code : G ↪ Word) (issue : Word → StateT S PMF Word) (I : Suite G q)
    (H : Word → Word) (g : G) (bit : Bool) (A : Adv q L G) (start : S) :
    reduced p L code issue I (fixed H) g bit A start=strong p L code issue I H g bit A start := by
  simp only [reduced,strong,externalLaw]

theorem expanded {O T : (z : Query G) → StateT (Finset Word × S) PMF (Repl G (Option G) z)}
    (reply : G → G → StateT S PMF (Reports G)) (ε : ℝ≥0∞) (h : ∀ z st,CloseTo (O z st) (T z st) ε)
    (z : Query G) (st : Finset Word × S) : CloseTo (expand O reply z st) (expand T reply z st) ε := by
  cases z with
  | inl x => exact h _ _
  | inr z => cases z with
    | inl ms => exact h _ _
    | inr cd => exact (h _ _).bind_left _

theorem portLoss (I : Suite G q) (H : Word → Word) (K : Word → StateT S PMF Word)
    (g pk : G) (bit : Bool) (decrypt : G → G) (ε : ℝ≥0∞)
    (bad : ∀ x s, (K x s).toOuterMeasure {r | r ≠ (H x,s)} ≤ ε)
    (D : ℕ) (pos : 1≤D) (ec : ∀ m d,(enc I g pk m d).IsQueryBounded D)
    (vc : ∀ ct d,(checkCT I ct d).IsQueryBounded D) (z : Query G) (st : Finset Word × S) :
    CloseTo (ordinary I K g pk bit decrypt z st) (external I H g pk bit decrypt z st) (D*ε) := by
  rw [←externalLaw]
  have step (x : Word) (s : S) : CloseTo (K x s) (fixed H x s) ε := by
    intro E
    by_cases good : (H x,s)∈E
    · simp [fixed,PMF.toOuterMeasure_pure_apply,good]
      exact ((K x s).toOuterMeasure.mono (Set.subset_univ E)).trans (((PMF.toOuterMeasure_apply_eq_one_iff (K x s) Set.univ).mpr (Set.subset_univ _)).le.trans le_self_add)
    · have sub : E ⊆ {r | r ≠ (H x,s)} := fun _ he eq => good (eq ▸ he)
      exact ((K x s).toOuterMeasure.mono sub).trans ((bad x s).trans le_add_self)
  have programs {α : Type} (P : Hash α) (h : P.IsQueryBounded D) (s : S) :=
    ThresholdGSHashRepair.simulateBudget K (fixed H) ε step P D h s
  rcases st with ⟨ban,s⟩
  cases z with
  | inl x => exact ((step x s).mono (by simpa [mul_comm] using mul_le_mul_right (a:=ε) (show (1:ℝ≥0∞)≤D by exact_mod_cast pos))).map _
  | inr z => cases z with
    | inl ms =>
      rcases ms with ⟨m,m',d⟩
      simp only [ordinary];split
      · exact (programs _ (ec _ _) s).map _
      · exact (CloseTo.refl _).mono zero_le
    | inr cd =>
      rcases cd with ⟨ct,d⟩
      simp only [ordinary];split
      · exact (CloseTo.refl _).mono zero_le
      · exact (programs _ (vc _ _) s).map _

theorem reducedLoss (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N))
    (code : G ↪ Word) (issue : Word → StateT S PMF Word) (I : Suite G q)
    (H : Word → Word) (K : Word → StateT S PMF Word) (g : G) (bit : Bool) (A : Adv q L G) (start : S)
    (ε : ℝ≥0∞) (bad : ∀ x s, (K x s).toOuterMeasure {r | r ≠ (H x,s)} ≤ ε)
    (D : ℕ) (pos : 1≤D) (ec : ∀ pk m d,(enc I g pk m d).IsQueryBounded D)
    (vc : ∀ ct d,(checkCT I ct d).IsQueryBounded D)
    (Q : ℕ) (ac : ∀ pk us cs,(A pk us cs).IsQueryBounded Q) :
    CloseTo (reduced p L code issue I K g bit A start) (strong p L code issue I H g bit A start) (Q*(D*ε)) := by
  unfold reduced strong
  apply CloseTo.bind_right
  intro a _
  apply CloseTo.bind_right
  intro r _
  apply ThresholdGSHashRepair.simulateBudget _ _ _ _ _ _ (ac ..)
  exact expanded _ _ (portLoss I H K g _ bit _ ε bad D pos (ec _) vc)

end Foundations.ThresholdGSSeparatedReduction
