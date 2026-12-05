import Definitions.Def_Foundations_OAEPTableGrowth

/-! # Adaptive challenge programming for a native three-port CCA client
Past challenge ciphertexts, malformed requests and public ROM reads
are handled by the original shared game. Up to three entries per request
give a quadratic clock loss for reprogramming on previously seen points. -/
namespace Foundations.OAEPChallengeClients
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPGuardedGame OAEPTableGrowth
open scoped ENNReal

private theorem steps {I S α : Type} (L H : I → StateT S PMF Word) (size : S → ℕ)
    (ε : ℝ≥0∞) (T : ℕ) (one : ∀ i s,size s≤3*T → CloseTo (L i s) (H i s) ε)
    (grow : ∀ i s a,a∈(H i s).support → size a.2≤size s+3)
    (P : ProbOracleComp (fun _ : I => Word) α) (n : ℕ) (bound : P.IsQueryBounded n)
    (s : S) (space : size s+3*n≤3*T) :
    CloseTo (ProbOracleComp.runWith L P s) (ProbOracleComp.runWith H P s) (n*ε) := by
  induction bound generalizing s with
  | pure a n => exact (CloseTo.refl _).mono zero_le
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      change CloseTo (ProbOracleComp.runWith L (ProbOracleComp.sample (OracleComp.query m) >>= cont) s)
        (ProbOracleComp.runWith H (ProbOracleComp.sample (OracleComp.query m) >>= cont) s) _
      rw [ProbOracleComp.runWith_sample_bind,ProbOracleComp.runWith_sample_bind]
      exact CloseTo.bind_right _ (fun a _ => ih a s (by simpa using space))
    | inr i =>
      change size s+3*(n+1)≤3*T at space
      change CloseTo ((L i s).bind _) ((H i s).bind _) _
      apply ((one i s (by omega)).bind (fun r hr =>
        ih r.1 r.2 (by have := grow i s r hr;omega))).mono
      change ε+n*ε≤((n+1:ℕ):ℝ≥0∞)*ε
      simp [add_mul,add_comm]

abbrev S := List Word × ROM.State
def size (s : S) := s.2.table.length

private theorem point (valid : Word → Bool) (enc fresh : Word → ROM.Game Word)
    (dec : Word → ROM.Game (Option Word)) (b : Bool) (δ : ℝ≥0∞)
    (law : ∀ m,valid m=true → ∀ st,CloseTo (enc m st) (fresh m st) (st.table.length*δ))
    (o : Fin 2 × Word) (s : S) :
    CloseTo (scheme valid enc dec b o s) (scheme valid fresh dec b o s) (size s*δ) := by
  unfold scheme
  split
  · split
    · rename_i m n he
      split
      · rename_i h
        have both : valid m=true ∧ valid n=true := by simp_all
        exact (law _ (by cases b <;> simp [both]) _).map _
      · exact (CloseTo.refl _).mono zero_le
    · exact (CloseTo.refl _).mono zero_le
  · exact (CloseTo.refl _).mono zero_le

private theorem growth (valid : Word → Bool) (fresh : Word → ROM.Game Word)
    (dec : Word → ROM.Game (Option Word)) (b : Bool)
    (encG : ∀ m,Adds (fresh m) 3) (decG : ∀ y,Adds (dec y) 3)
    (o : Fin 2 × Word) (s : S) (a : Word × S) (ha : a∈(scheme valid fresh dec b o s).support) :
    size a.2≤size s+3 := by
  unfold scheme at ha
  split at ha
  · split at ha
    · split at ha
      · obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
        exact encG _ _ _ hr
      · obtain rfl := (PMF.mem_support_pure_iff ..).mp ha;exact Nat.le_add_right _ _
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp ha;exact Nat.le_add_right _ _
  · split at ha
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp ha;exact Nat.le_add_right _ _
    · obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
      exact decG _ _ _ hr

theorem adaptive (p : ROM.Params) (valid : Word → Bool) (enc fresh : Word → ROM.Game Word)
    (dec : Word → ROM.Game (Option Word)) (δ : ℝ≥0∞)
    (law : ∀ m,valid m=true → ∀ st,CloseTo (enc m st) (fresh m st) (st.table.length*δ))
    (encG : ∀ m,Adds (fresh m) 3) (decG : ∀ y,Adds (dec y) 3)
    (A : Machine 3) (b : Bool) (input : Word) :
    CloseTo (ROM.runAdversary p A (scheme valid enc dec b) input ([],empty))
      (ROM.runAdversary p A (scheme valid fresh dec b) input ([],empty))
      (A.time*((3*A.time:ℕ)*δ)) := by
  apply steps _ _ size _ A.time _ _ _ _ (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1
      _ (by simp [size,empty])
  · rintro ⟨op,x⟩ s hs
    refine Fin.lastCases ?_ (fun i => ?_) op
    · exact (CloseTo.refl _).mono zero_le
    · simp only [Fin.lastCases_castSucc]
      apply (point valid enc fresh dec b δ law (i,x) s).mono
      gcongr <;> exact_mod_cast hs
  · rintro ⟨op,x⟩ s a
    refine Fin.lastCases ?_ (fun i => ?_) op
    · intro ha
      change a∈((ROM.hash p true x s.2).map _).support at ha
      obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
      exact (OAEPTableGrowth.hash p true x _ _ hr).trans (by unfold size;simp)
    · simp only [Fin.lastCases_castSucc];exact growth valid fresh dec b encG decG (i,x) s a

end Foundations.OAEPChallengeClients
