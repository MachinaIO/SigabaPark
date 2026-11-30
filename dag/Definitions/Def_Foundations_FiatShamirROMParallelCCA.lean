import Definitions.Def_Foundations_ROMPKE
import CslibFrontier.Crypto.Game.CloseTo.UntilBad

/-! # Parallel one-challenge CCA in the shared ROM
Boneh–Shoup §19.9.2.2. A machine may request one list of decryptions before or after
the single accepted challenge. Every entry of a post-challenge batch must differ from
the challenge ciphertext. The public hash, challenge encryption and all decryptions share
one table. Replacing the entire accepted batch by a simulator incurs its joint error
once, regardless of the adversary's subsequent queries. -/
namespace Foundations.FiatShamirROMParallelCCA
open SigabaNeo Cslib ROM Probability
open scoped ENNReal

structure Session where
  used : Bool
  challenges : List Word
  oracle : ROM.State

abbrev Query := Fin 3 × Word
abbrev Batch := List Word → ROM.Game Word

def listCode : List Word ↪ Word := ⟨encodeTuple,encodeTuple_injective⟩

noncomputable def legal (s : Session) (w : Word) : Option (List Word) := do
  if s.used then none else
    let xs ← decodeBy listCode w
    if xs.any (fun c => c ∈ s.challenges) then none else some xs

noncomputable def decrypt (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (sk : Word) : Batch :=
  fun xs => do
    let answers ← xs.mapM fun c => do
      return PKE.encResult (PKE.decodeResult p (← ROMPKE.dec h p I sk c))
    return encodeTuple answers

noncomputable def handler (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation)
    (b : Bool) (pk : Word) (batch : Batch) (q : Query) (s : Session) : PMF (Word × Session) :=
  if q.1 = 0 then
    (ROMPKE.encryptQuery h p I true b pk q.2 (s.challenges,s.oracle)).map fun r =>
      (r.1,⟨s.used,r.2.1,r.2.2⟩)
  else if q.1 = 1 then
    match legal s q.2 with
    | none => PMF.pure ([],s)
    | some xs => (batch xs s.oracle).map fun r => (r.1,⟨true,s.challenges,r.2⟩)
  else (ROM.hash h true q.2 s.oracle).map fun r => (r.1,⟨s.used,s.challenges,r.2⟩)

noncomputable def game (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation)
    (b : Bool) (A : Machine 3) (batch : Word → Word → Batch) :=
  (ROMPKE.keyGen h p I empty).bind fun k =>
    A.runWith (handler h p I b k.1.1 (batch k.1.1 k.1.2)) (PKE.view p k.1.1) ⟨false,[],k.2⟩

def Secure (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) :=
  ∀ A : Machine 3, IndistBits p.secBits A.cost
    (outputsOne (game h p I false A (fun _ => decrypt h p I)))
    (outputsOne (game h p I true A (fun _ => decrypt h p I)))

theorem once {α : Type} (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation)
    (b : Bool) (pk : Word) (L H : Batch) (ε : ℝ≥0∞)
    (hop : ∀ xs s, CloseTo (L xs s) (H xs s) ε)
    (P : ProbOracleComp (fun _ : Query => Word) α) (s : Session) :
    CloseTo (ProbOracleComp.runWith (handler h p I b pk L) P s)
      (ProbOracleComp.runWith (handler h p I b pk H) P s) (if s.used then 0 else ε) := by
  induction P using ProbOracleComp.induction generalizing s with
  | pure a => exact (CloseTo.refl _).mono zero_le
  | sample_bind n next ih =>
    rw [ProbOracleComp.runWith_sample_bind,ProbOracleComp.runWith_sample_bind]
    exact CloseTo.bind_right _ fun a _ => ih a s
  | query_bind q next ih =>
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,handler]
    split
    · simp only [PMF.bind_map]
      exact CloseTo.bind_right _ fun r _ => ih r.1 ⟨s.used,r.2.1,r.2.2⟩
    · split
      · cases eq : legal s q.2 with
        | none => simp only [PMF.pure_bind]; exact ih [] s
        | some xs =>
          have good : s.used = false := by
            cases hu : s.used <;> simp_all [legal]
          simp only [PMF.bind_map,good,Bool.false_eq_true,ite_false]
          rw [← add_zero ε]
          apply CloseTo.bind (hop xs s.oracle)
          intro r hr
          exact ih r.1 ⟨true,s.challenges,r.2⟩
      · simp only [PMF.bind_map]
        exact CloseTo.bind_right _ fun r _ => ih r.1 ⟨s.used,s.challenges,r.2⟩

theorem game_hop (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation)
    (b : Bool) (A : Machine 3) (simulated : Word → Batch) (ε : ℝ≥0∞)
    (hop : ∀ k ∈ (ROMPKE.keyGen h p I empty).support, ∀ xs s,
      CloseTo (decrypt h p I k.1.2 xs s) (simulated k.1.1 xs s) ε) :
    CloseTo (game h p I b A (fun _ => decrypt h p I))
      (game h p I b A (fun pk _ => simulated pk)) ε :=
  CloseTo.bind_right _ fun k hk =>
    once h p I b k.1.1 _ _ ε (hop k hk) _ ⟨false,[],k.2⟩

end Foundations.FiatShamirROMParallelCCA
