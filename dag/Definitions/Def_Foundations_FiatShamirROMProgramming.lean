import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import Definitions.Def_Foundations_ROMProgramming
import Definitions.Def_Foundations_SigmaStat
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming

/-! # Programming the challenge for a Fiat–Shamir proof
Boneh–Shoup Theorem 20.3, Figure 20.2. Both kernels return the encoded proof and the complete
shared ROM state. The simulated kernel samples a challenge and invokes the Sigma simulator
on the statement alone. At a previously occupied coordinate it overwrites the challenge.
The exact special-HVZK hypothesis compares the underlying machines' conditional transcripts. -/
namespace Foundations.FiatShamirROMProgramming
open SigabaNeo Cslib ROM SigmaProtocol Interactive Probability
open scoped ENNReal

variable {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)

def coordinate (label t : Word) := encodeTuple [label,t]

def address (y : R.Y) := coordinate (R.encY y)

theorem coordinate_inj (label : Word) : Function.Injective (coordinate label) := by
  intro t u eq
  simpa using encodeTuple_injective eq

def result (s : ROM.State) (label : Word) (tz : Word × Word) (c : Word) : Word × ROM.State :=
  (encodeTuple [tz.1,tz.2], program (record false s (coordinate label tz.1)) (coordinate label tz.1) c)

noncomputable def real (h : ROM.Params) (x : R.X) (y : R.Y) (s : ROM.State) (label : Word) :=
  (commit p I x y).bind fun ts =>
    (ROM.hash h false (coordinate label ts.1) s).bind fun cs =>
      (respond p I x y ts.2 cs.1).map fun z => (encodeTuple [ts.1,z],cs.2)

noncomputable def simulated (y : R.Y) (s : ROM.State) (label : Word) :=
  (uniformWord p.chalLen).bind fun c =>
    (simulate p I y c).map fun tz => result s label tz c

noncomputable def programmed (x : R.X) (y : R.Y) (s : ROM.State) (label : Word) :=
  (commit p I x y).bind fun ts => (uniformWord p.chalLen).bind fun c =>
    (respond p I x y ts.2 c).map fun z => result s label (ts.1,z) c

theorem programmed_transcript (x : R.X) (y : R.Y) (s : ROM.State) (label : Word) :
    programmed p I x y s label = (uniformWord p.chalLen).bind fun c =>
      (honestGiven p I x y c).map fun tz => result s label tz c := by
  unfold programmed
  rw [PMF.bind_comm (commit p I x y) (uniformWord p.chalLen)]
  simp [honestGiven,PMF.map_bind,PMF.map_comp,Function.comp_def]

theorem simulate_eq (hv : SpecialHVZK R p I) (x : R.X) (y : R.Y) (xy : R.rel x y) (s : ROM.State) (label : Word) :
    simulated p I y s label = programmed p I x y s label := by
  unfold programmed simulated
  rw [PMF.bind_comm (commit p I x y) (uniformWord p.chalLen)]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  rw [hv.2 x y xy c (BitString.length_of_mem_support_uniformList hc)]
  simp [honestGiven,PMF.map_bind,PMF.map_comp,Function.comp_def]

def Unpredictable (δ : ℝ≥0∞) := ∀ (x : R.X) (y : R.Y), R.rel x y → ∀ t : Word,
  ((commit p I x y).map Prod.fst) t ≤ δ

theorem programming_step (h : ROM.Params) (len : h.outLen=p.chalLen) (δ : ℝ≥0∞)
    (unpred : Unpredictable (R := R) p I δ)
    (x : R.X) (y : R.Y) (xy : R.rel x y) (s : ROM.State) (label : Word)
    (fits : ∀ ts ∈ (commit p I x y).support, (coordinate label ts.1).length ≤ h.maxInput) :
    CloseTo (real p I h x y s label) (programmed p I x y s label) (s.table.length * δ) := by
  let bad : Set (Word × Word) := {ts | ∃ e ∈ s.table, e.1 = coordinate label ts.1}
  apply (CloseTo.bind_of_eq_on (commit p I x y) _ _ bad ?_).mono
  · exact RandomOracle.toOuterMeasure_exists_mem_fst_eq_le
      (RandomOracle.map_comp_apply_le_of_injective (coordinate_inj label) (unpred x y xy)) s.table
  · intro ts ht good
    have fresh : s.table.lookup (coordinate label ts.1) = none := by
      cases he : s.table.lookup (coordinate label ts.1) with
      | none => rfl
      | some w =>
        obtain ⟨l,k,eq,_⟩ := List.lookup_eq_some_iff.mp he
        exact (good ⟨(_,w),eq ▸ List.mem_append_right _ (List.mem_cons_self ..),rfl⟩).elim
    rw [hash_fresh _ _ _ _ (fits ts ht) fresh,PMF.bind_map,len]
    rfl

end Foundations.FiatShamirROMProgramming

namespace Foundations.FiatShamirROMProgramming
open SigabaNeo Cslib ROM SigmaProtocol Probability
open scoped ENNReal

abbrev Query := Fin 2 × Word
def proofCost (q : Query) := if q.1 = 0 then 1 else 0

open Classical in
noncomputable def request (R : Relation) (w : Word) : Option (R.X × R.Y) := do
  let [xw,yw] ← decodeArgs 2 w | none
  let x ← decodeBy R.encX xw
  let y ← decodeBy R.encY yw
  if R.rel x y then some (x,y) else none

noncomputable def handler (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (h : ROM.Params) (sim : Bool) (q : Query) (s : ROM.State) : PMF (Word × ROM.State) :=
  if q.1 = 0 then
    match request R q.2 with
    | none => PMF.pure ([],s)
    | some (x,y) => if sim then simulated p I y s (R.encY y) else real p I h x y s (R.encY y)
  else ROM.hash h true q.2 s

theorem request_valid (R : Relation) (w : Word) (x : R.X) (y : R.Y)
    (hr : request R w = some (x,y)) : R.rel x y := by
  classical
  simp only [request, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
  obtain ⟨_,_,hr⟩ := hr
  split at hr
  · simp only [Option.bind_eq_some_iff] at hr
    obtain ⟨_,_,_,_,hr⟩ := hr
    split at hr <;> simp_all
  · contradiction

theorem sim_growth (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (h : ROM.Params) (q : Query) (s : ROM.State) (r) (hr : r ∈ (handler R p I h true q s).support) :
    r.2.table.length ≤ s.table.length+1 := by
  unfold handler at hr
  split at hr
  · split at hr
    · rw [PMF.mem_support_pure_iff] at hr; subst r; simp
    · simp only [ite_true,simulated,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hr
      obtain ⟨_,_,_,_,rfl⟩ := hr
      simp [result,program,record]
  · by_cases valid : q.2.length ≤ h.maxInput
    · cases he : s.table.lookup q.2 with
      | none =>
        rw [hash_fresh _ _ _ _ valid he,PMF.mem_support_map_iff] at hr
        obtain ⟨v,hv,rfl⟩ := hr
        simp [program,record]
      | some c =>
        rw [hash_hit _ _ _ _ _ valid he,PMF.mem_support_pure_iff] at hr
        subst r; simp [record]
    · simp [ROM.hash,valid] at hr; subst r; simp [record]

theorem adaptive {α S : Type} (size : S → ℕ) (L H : Query → StateT S PMF Word)
    (ε : ℝ≥0∞) (Q : ℕ)
    (step : ∀ q (s : S), size s ≤ Q →
      CloseTo (L q s) (H q s) ((proofCost q : ℝ≥0∞) * ε))
    (grow : ∀ q (s : S) r, r ∈ (H q s).support → size r.2 ≤ size s+1)
    (P : ProbOracleComp (fun _ : Query => Word) α) (n : ℕ) (hn : P.IsQueryBounded n)
    (k : ℕ) (hk : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost) P k)
    (s : S) (room : size s+n ≤ Q) :
    CloseTo (ProbOracleComp.runWith L P s) (ProbOracleComp.runWith H P s) (k * ε) := by
  induction hn generalizing k s with
  | pure a n => exact (CloseTo.refl _).mono zero_le
  | liftBind q cont n _ ih =>
    obtain ⟨leq,hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hk
    cases q with
    | inl m =>
      change CloseTo (ProbOracleComp.runWith L (ProbOracleComp.sample (OracleComp.query m) >>= cont) s)
        (ProbOracleComp.runWith H (ProbOracleComp.sample (OracleComp.query m) >>= cont) s) _
      rw [ProbOracleComp.runWith_sample_bind,ProbOracleComp.runWith_sample_bind]
      apply CloseTo.bind_right
      intro a _
      exact ih a k (by simpa using hcont a) s (by simpa using room)
    | inr q =>
      change CloseTo ((L q s).bind _) ((H q s).bind _) _
      have cost : proofCost q ≤ k := leq
      have room' : size s+(n+1) ≤ Q := room
      apply (CloseTo.bind (step q s (by omega)) (fun r hr =>
        ih r.1 (k-proofCost q) (hcont r.1) r.2 (by have := grow q s r hr; omega))).mono
      rw [← add_mul,← Nat.cast_add]
      exact le_of_eq (by rw [Nat.add_sub_of_le cost])

/-- Game 20.3 with machine adversaries and a programmable shared ROM. A proof request
includes its witness for validation by the challenger. The simulator receives only the
statement. With at most k proof calls and Q total calls the programming loss is k Q δ. -/
theorem transcript_error (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (h : ROM.Params) (len : h.outLen=p.chalLen) (δ : ℝ≥0∞) (unpred : Unpredictable (R := R) p I δ)
    (η : ℝ≥0∞) (approx : ∀ (x : R.X) (y : R.Y), R.rel x y → ∀ c, IsChal p c →
      CloseTo (honestGiven p I x y c) (simulate p I y c) η)
    (fits : ∀ (x : R.X) (y : R.Y), R.rel x y → ∀ ts ∈ (commit p I x y).support,
      (address y ts.1).length ≤ h.maxInput)
    (A : Machine 2) (input : Word) (Q k : ℕ)
    (total : (A.machine.runOracle A.time input).IsQueryBounded Q)
    (proofs : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost) (A.machine.runOracle A.time input) k) :
    CloseTo (A.runWith (handler R p I h false) input empty)
      (A.runWith (handler R p I h true) input empty) (k*(Q*δ+η)) := by
  apply adaptive (fun s : ROM.State => s.table.length) _ _ (Q*δ+η) Q _ (sim_growth R p I h) _ _ total _ proofs _ (by simp [empty])
  intro q s hs
  by_cases op : q.1 = 0
  · simp only [handler,op,ite_true,proofCost,Nat.cast_one,one_mul]
    cases e : request R q.2 with
    | none => exact (CloseTo.refl _).mono zero_le
    | some v =>
      obtain ⟨x,y⟩ := v
      have xy := request_valid R _ _ _ e
      have first := (programming_step p I h len δ unpred x y xy s (R.encY y) (fits x y xy)).mono
        (mul_le_mul' (show (s.table.length : ℝ≥0∞) ≤ Q by exact_mod_cast hs) (le_refl δ))
      apply first.trans
      rw [programmed_transcript]
      exact CloseTo.bind_right _ fun c hc =>
        (approx x y xy c (BitString.length_of_mem_support_uniformList hc)).map _
  · simp only [handler,op,ite_false,proofCost,Nat.cast_zero,zero_mul]
    exact CloseTo.refl _

end Foundations.FiatShamirROMProgramming

namespace Foundations.FiatShamirROMProgramming
open SigabaNeo Cslib ROM SigmaProtocol Probability
open scoped ENNReal

/-- A commitment min-entropy of 2λ bits suffices for λ bits in the stable
cost/advantage-squared metric at arbitrary adversary clocks. -/
theorem exact_bits (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (h : ROM.Params) (len : h.outLen=p.chalLen) (b : ℕ)
    (unpred : Unpredictable (R := R) p I ((2:ℝ≥0∞)^(2*b))⁻¹) (hv : SpecialHVZK R p I)
    (fits : ∀ (x : R.X) (y : R.Y), R.rel x y → ∀ ts ∈ (commit p I x y).support,
      (address y ts.1).length ≤ h.maxInput)
    (A : Machine 2) (input : Word) :
    IndistBits b A.cost (outputsOne (A.runWith (handler R p I h false) input empty))
      (outputsOne (A.runWith (handler R p I h true) input empty)) := by
  let L := A.runWith (handler R p I h false) input empty
  let H := A.runWith (handler R p I h true) input empty
  let E : Set (Word × ROM.State) := {r | r.1=[true]}
  let a := |(L.toOuterMeasure E).toReal - (H.toOuterMeasure E).toReal|
  let N : ℝ := 2^b
  have npos : 0 < N := by dsimp [N]; positivity
  have total := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time input).1
  have signs : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time input) A.time := total.of_le (by
        intro q; cases q <;> simp [proofCost]; split <;> decide)
  have dist := transcript_error R p I h len _ unpred 0
    (fun x y xy c hc => by rw [hv.2 x y xy c hc]; exact CloseTo.refl _)
    fits A input A.time A.time total signs
  let loss : ℝ≥0∞ := A.time*(A.time*((2:ℝ≥0∞)^(2*b))⁻¹)
  have finiteLoss : loss ≠ ⊤ := by dsimp [loss]; finiteness
  have d : CloseTo L H (ENNReal.ofReal loss.toReal) := by
    rw [ENNReal.ofReal_toReal finiteLoss]; simpa [L,H,loss] using dist
  have bound : a ≤ A.time*(A.time*(N*N)⁻¹) := by
    have h' := d.abs_toReal_sub_le ENNReal.toReal_nonneg E
    simpa [a,loss,N,two_mul,pow_add] using h'
  have one (D : PMF (Word × ROM.State)) : (D.toOuterMeasure E).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (Probability.PMF.toOuterMeasure_le_one D E)
  have small : a ≤ 1 := by
    simpa [a] using abs_sub_le_of_le_of_le ENNReal.toReal_nonneg (one L) ENNReal.toReal_nonneg (one H)
  have a0 : 0 ≤ a := abs_nonneg _
  have square : a^2 ≤ a := by nlinarith
  have timeCost : (A.time : ℝ) ≤ A.cost := by exact_mod_cast (Nat.le_add_right A.time A.descLen)
  change N * ((L.toOuterMeasure E).toReal - (H.toOuterMeasure E).toReal)^2 ≤ _
  rw [← sq_abs]
  change N*a^2 ≤ _
  by_cases big : N ≤ A.time
  · calc _ ≤ N * 1 := by gcongr; linarith
         _ ≤ _ := by linarith
  · have time0 : (0 : ℝ) ≤ A.time := by positivity
    have pbound : a*(N*N) ≤ (A.time:ℝ)*A.time := by
      rw [← le_div_iff₀ (mul_pos npos npos)]
      simpa [div_eq_mul_inv,mul_assoc] using bound
    have hta : (A.time:ℝ)*A.time ≤ A.time*N := by gcongr; linarith
    have hmul : (N*a)*N ≤ (A.time:ℝ)*N := by linarith only [pbound,hta]
    have ha := (mul_le_mul_iff_left₀ npos).mp hmul
    exact ((mul_le_mul_of_nonneg_left square npos.le).trans ha).trans timeCost

end Foundations.FiatShamirROMProgramming
