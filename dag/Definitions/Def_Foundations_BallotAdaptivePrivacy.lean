import Definitions.Def_Foundations_BallotOraclePrivacy

/-! Adaptive ballot proof requests and public hash queries use the same cache.
The distance bound includes the observer's whole final cache. -/
namespace Foundations.BallotAdaptivePrivacy
open Cslib SigabaNeo ROM Interactive Probability FiatShamirROMProgramming
open BallotProofCompression BallotProofGeneration ElGamalStatementSigma
open scoped ENNReal
variable {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    [AddCommGroup C] [Fintype C] [DecidableEq C]
structure Codec (G C : Type) (q : ℕ) where
  voter : Word → Option (G × ZMod q × Bool)
  addr : Word → Option (Cipher G × First G)
  ticket : Ticket C q → Word
  hash : C → Word

noncomputable def publicHash (K : Codec G C q) (w : Word) (s : Log G C) : PMF (Word × Log G C) :=
  match K.addr w with
  | none => PMF.pure ([],s)
  | some a => match s.lookup a with
    | some c => PMF.pure (K.hash c,s)
    | none => (PMF.uniformOfFintype C).map fun c => (K.hash c,(a,c)::s)

noncomputable def serve (g : G) (ι : C ↪ ZMod q) (K : Codec G C q) (sim : Bool) (op : Query) (s : Log G C) :=
  if op.1=0 then match K.voter op.2 with
    | none => PMF.pure ([],s)
    | some (key,r,b) =>
      (if sim then BallotProofGeneration.simulated g ι (encrypt g key r b) s
       else BallotOraclePrivacy.real g ι key r b s).map (Prod.map K.ticket id)
  else publicHash K op.2 s

private theorem growth (g : G) (ι : C ↪ ZMod q) (K : Codec G C q) (op : Query) (s : Log G C) (v)
    (hv : v ∈ (serve g ι K true op s).support) : v.2.length≤s.length+1 := by
  unfold serve at hv
  split at hv
  · split at hv
    · simp only [PMF.mem_support_pure_iff] at hv;subst v;simp
    · simp only [ite_true,BallotProofGeneration.simulated,PMF.mem_support_map_iff,PMF.mem_support_bind_iff] at hv
      obtain ⟨_,⟨_,_,_,_,rfl⟩,rfl⟩ := hv
      simp [output]
  · unfold publicHash at hv
    split at hv
    · rw [PMF.mem_support_pure_iff] at hv;subst v;simp
    · split at hv
      · rw [PMF.mem_support_pure_iff] at hv;subst v;simp
      · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv;simp

theorem adaptive (g : G) (ι : C ↪ ZMod q) (inj : Function.Injective (fun z : ZMod q => z • g))
    (K : Codec G C q) (A : Machine 2) (w : Word) (n k : ℕ) (s : Log G C)
    (total : (A.machine.runOracle A.time w).IsQueryBounded n)
    (proofs : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost) (A.machine.runOracle A.time w) k) :
    CloseTo (A.runWith (serve g ι K false) w s) (A.runWith (serve g ι K true) w s)
      (k*((s.length+n : ℕ)*(q : ℝ≥0∞)⁻¹)) := by
  apply FiatShamirROMProgramming.adaptive List.length _ _ _ (s.length+n) _ (growth g ι K) _ _ total _ proofs _ le_rfl
  intro op tab room
  by_cases h : op.1=0
  · simp only [serve,h,ite_true,proofCost,Nat.cast_one,one_mul]
    split
    · exact (CloseTo.refl _).mono zero_le
    · rename_i key r b _
      apply ((BallotOraclePrivacy.privacy g ι inj key r b tab).map _).mono
      gcongr
  · simp only [serve,h,ite_false,proofCost,Nat.cast_zero,zero_mul]
    exact CloseTo.refl _

end Foundations.BallotAdaptivePrivacy
