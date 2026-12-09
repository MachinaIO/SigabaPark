import Definitions.Def_Foundations_FiatShamirROMComputational
import CslibFrontier.Crypto.Game.Hybrid

/-! # Adaptive single-conversation embedding for Fiat–Shamir NIZK
Boneh–Shoup §20.4.2. Prefix hybrids number submissions to the proof port, including
malformed submissions. At the selected position the adapter consumes at most one
computational-HVZK transcript. Hash calls on either side of this position continue with
the same table. The position is sampled before the run; the same index distribution is
used in both experiments. -/
namespace Foundations.FSAdaptiveHybrid
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FiatShamirROMComputational
open scoped ENNReal

variable (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params)

noncomputable def kernel (sim : Bool) (q : Query) (s : ROM.State) : PMF (Word × ROM.State) :=
  if q.1=0 then
    match request R q.2 with
    | none => PMF.pure ([],s)
    | some (x,y) => if sim then simulated p I y s (R.encY y) else programmed p I x y s (R.encY y)
  else ROM.hash h true q.2 s

abbrev S := ℕ × ROM.State

def tick (q : Query) (s : S) (r : Word × ROM.State) : Word × S := (r.1,s.1+proofCost q,r.2)

noncomputable def prefixHandler (j : ℕ) (q : Query) (s : S) :=
  (kernel R p I h (decide (s.1<j)) q s.2).map (tick q s)

/-- The supplied oracle receives a canonical witness/statement proof request only on the
selected proof-port submission. No other branch uses it. -/
noncomputable def adapter (oracle : Word → PMF (Word × Bool)) (j : ℕ) (q : Query) (s : S) :=
  (if q.1=0 ∧ s.1=j then
    match request R q.2 with
    | none => PMF.pure ([],s.2)
    | some (x,y) => (oracle (encodeTuple [R.encX x,R.encY y])).map (post (R.encY y) s.2)
  else kernel R p I h (decide (s.1<j)) q s.2).map (tick q s)

theorem pivot (j : ℕ) (b : Bool) :
    adapter R p I h (fun w => chvzkOracle R p I b (0,w) false) j =
      prefixHandler R p I h (j+b.toNat) := by
  funext q s
  unfold adapter prefixHandler
  by_cases e : q.1=0 ∧ s.1=j
  · rw [if_pos e]
    simp only [kernel,e.1,ite_true]
    cases hr : request R q.2 with
    | none => rfl
    | some xy =>
      rcases xy with ⟨x,y⟩
      dsimp only
      rw [embedded R p I x y (request_valid R _ _ _ hr) s.2 (R.encY y) b]
      cases b <;> simp [e.2]
  · rw [if_neg e]
    by_cases op : q.1=0
    · have ne : s.1 ≠ j := fun eq => e ⟨op,eq⟩
      have eq : (s.1<j) = (s.1<j+b.toNat) := by cases b <;> simp <;> omega
      have d : decide (s.1<j) = decide (s.1<j+b.toNat) := by simp [eq]
      rw [d]
    · simp only [kernel,op,ite_false]

noncomputable def game (A : Machine 2) (input : Word) (j : ℕ) : Crypto.Game :=
  (A.runWith (prefixHandler R p I h j) input (0,empty)).map fun r => decide (r.1=[true])

noncomputable def test (A : Machine 2) (input : Word) (j : ℕ) (b : Bool) : Crypto.Game :=
  (A.runWith (adapter R p I h (fun w => chvzkOracle R p I b (0,w) false) j) input (0,empty)).map
    fun r => decide (r.1=[true])

theorem test_eq (A : Machine 2) (input : Word) (j : ℕ) (b : Bool) :
    test R p I h A input j b = game R p I h A input (j+b.toNat) := by
  rw [test,game,pivot]

noncomputable def uniformTest (A : Machine 2) (input : Word) (k : ℕ) (b : Bool) : Crypto.Game :=
  (Probability.PMF.uniformOfFintype (Fin (2^k))).bind fun i => test R p I h A input i.val b

/-- Exactly k fair bits select the proof submission, giving the explicit factor 2^k. -/
theorem average (A : Machine 2) (input : Word) (k : ℕ) :
    Crypto.Game.advantage (game R p I h A input 0) (game R p I h A input (2^k)) =
    (2^k : ℕ) * Crypto.Game.advantage (uniformTest R p I h A input k false)
      (uniformTest R p I h A input k true) := by
  simpa [uniformTest,test_eq] using Crypto.Game.advantage_hybrid_average
    (game R p I h A input) (2^k) (2^k) le_rfl

/-- Once a prefixHandler covers the remaining query budget, every future proof call is simulated. -/
theorem endpoint {α : Type} (P : ProbOracleComp (fun _ : Query => Word) α) (n : ℕ)
    (bound : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost) P n)
    (j : ℕ) (s : S) (room : s.1+n ≤ j) :
    (ProbOracleComp.runWith (prefixHandler R p I h j) P s).map (Prod.map id Prod.snd) =
      ProbOracleComp.runWith (kernel R p I h true) P s.2 := by
  induction bound generalizing s with
  | pure a n => simp [Prod.map]
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      change (ProbOracleComp.runWith _ (ProbOracleComp.sample (OracleComp.query m) >>= cont) s).map _ =
        ProbOracleComp.runWith _ (ProbOracleComp.sample (OracleComp.query m) >>= cont) s.2
      rw [ProbOracleComp.runWith_sample_bind,ProbOracleComp.runWith_sample_bind,PMF.map_bind]
      exact congrArg _ (funext fun a => ih a s (by simpa using room))
    | inr q =>
      change (((prefixHandler R p I h j q s).bind _).map _) = (kernel R p I h true q s.2).bind _
      have fit : s.1+(n+proofCost q) ≤ j := room
      have eq : kernel R p I h (decide (s.1<j)) q s.2 = kernel R p I h true q s.2 := by
        by_cases op : q.1=0
        · have lt : s.1<j := by simp [proofCost,op] at fit; omega
          simp [lt]
        · simp [kernel,op]
      simp only [prefixHandler,eq,PMF.bind_map,PMF.map_bind,Function.comp_def]
      apply congrArg
      funext r
      exact ih r.1 (s.1+proofCost q,r.2) (by dsimp; omega)

theorem initial {α : Type} (P : ProbOracleComp (fun _ : Query => Word) α) (s : S) :
    (ProbOracleComp.runWith (prefixHandler R p I h 0) P s).map (Prod.map id Prod.snd) =
      ProbOracleComp.runWith (kernel R p I h false) P s.2 := by
  apply ProbOracleComp.runWith_map_state
  intro q st
  simp [prefixHandler,PMF.map_comp,Function.comp_def,tick]
  apply PMF.map_id

open Probability

theorem kernel_sim : kernel R p I h true = handler R p I h true := by
  funext q s
  unfold kernel handler
  split <;> rfl

theorem prog_growth (q : Query) (s : ROM.State) (r)
    (mem : r ∈ (kernel R p I h false q s).support) : r.2.table.length ≤ s.table.length+1 := by
  by_cases op : q.1=0
  · simp only [kernel,op,ite_true] at mem
    split at mem
    · rw [PMF.mem_support_pure_iff] at mem
      subst r
      simp
    · simp only [Bool.false_eq_true,ite_false,programmed_transcript,PMF.mem_support_bind_iff,
        PMF.mem_support_map_iff] at mem
      obtain ⟨_,_,_,_,rfl⟩ := mem
      simp [result,program,record]
  · apply sim_growth R p I h q s r
    simpa [op,handler,kernel] using mem

noncomputable def observed (A : Machine 2) (input : Word) (H : Query → StateT ROM.State PMF Word) :
    Crypto.Game := (A.runWith H input empty).map fun r => decide (r.1=[true])

theorem first_game (A : Machine 2) (input : Word) :
    observed A input (kernel R p I h false) = game R p I h A input 0 := by
  unfold observed game Machine.runWith
  rw [← initial R p I h _ (0,empty), PMF.map_comp]
  rfl

theorem last_game (A : Machine 2) (input : Word) (k : ℕ)
    (bound : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time input) k) :
    observed A input (handler R p I h true) = game R p I h A input k := by
  unfold observed game Machine.runWith
  rw [← kernel_sim R p I h, ← endpoint R p I h _ k bound k (0,empty) (by simp),PMF.map_comp]
  rfl

/-- In the ROM the adaptive advantage is bounded by the programming collision probability plus
the dyadic hybrid factor times the advantage of one embedded computational-HVZK conversation. -/
theorem reduction (len : h.outLen=p.chalLen) (δ : ℝ≥0∞) (unpred : Unpredictable (R := R) p I δ)
    (fits : ∀ (x : R.X) (y : R.Y), R.rel x y → ∀ ts ∈ (commit p I x y).support,
      (address y ts.1).length ≤ h.maxInput)
    (A : Machine 2) (input : Word) (Q k : ℕ)
    (total : (A.machine.runOracle A.time input).IsQueryBounded Q)
    (proofs : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time input) (2^k)) :
    (Crypto.Game.advantage (observed A input (handler R p I h false))
        (observed A input (handler R p I h true)) : ℝ≥0∞) ≤
      (2^k : ℕ)*(Q*δ)+(2^k : ℕ)*(Crypto.Game.advantage (uniformTest R p I h A input k false)
        (uniformTest R p I h A input k true) : ℝ≥0∞) := by
  have hop : CloseTo (A.runWith (handler R p I h false) input empty)
      (A.runWith (kernel R p I h false) input empty) ((2^k : ℕ)*(Q*δ)) := by
    apply adaptive (fun s : ROM.State => s.table.length) _ _ (Q*δ) Q _ (prog_growth R p I h)
      _ _ total _ proofs _ (by simp [empty])
    intro q s hs
    by_cases op : q.1=0
    · simp only [handler,kernel,op,ite_true,proofCost,Nat.cast_one,one_mul]
      cases e : request R q.2 with
      | none => exact (CloseTo.refl _).mono zero_le
      | some v =>
        obtain ⟨x,y⟩ := v
        have xy := request_valid R _ _ _ e
        exact (programming_step p I h len δ unpred x y xy s (R.encY y) (fits x y xy)).mono
          (mul_le_mul' (show (s.table.length : ℝ≥0∞) ≤ Q by exact_mod_cast hs) le_rfl)
    · simp [handler,kernel,op,proofCost,CloseTo.refl]
  have left := Crypto.Game.closeTo_iff_coe_advantage_le.mp
    (hop.map (fun r => decide (r.1=[true])))
  change (Crypto.Game.advantage (observed A input _) (observed A input _) : ℝ≥0∞) ≤ _ at left
  rw [first_game] at left
  rw [last_game R p I h A input _ proofs]
  exact (ENNReal.coe_le_coe.mpr (Crypto.Game.advantage_triangle _ (game R p I h A input 0) _)).trans
    (by rw [ENNReal.coe_add,average,ENNReal.coe_mul,ENNReal.coe_natCast]; exact add_le_add left le_rfl)

end Foundations.FSAdaptiveHybrid
