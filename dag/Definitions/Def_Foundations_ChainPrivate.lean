import Definitions.Def_Foundations_ChainReplay
import Definitions.Def_Foundations_ChainIndex
/-! Boneh–Shoup Theorem 18.5 with corrected n-use indexing. If the final listen count is q less than n, success is bounded by an explicit hash inverter on level n−q. The factor sums over all possible stopping rounds, independent of the attacking machine. An execution making at least n listens cannot win. -/
namespace Foundations.ChainPrivate
open SigabaNeo SigabaNeo.Inline Cslib ChainReplay MeasureTheory
open StreamSessions (Word enc)
abbrev P := ProbOracleComp (fun _ : Fin 1 × Word => Word) Word
noncomputable def oracle (F : ℕ → Word) (_ : Fin 1 × Word) (i : ℕ) := PMF.pure (F (i+1),i+1)
theorem monotone (F : ℕ → Word) (c : P) (i : ℕ) (z : Word × ℕ) (hz : z∈(ProbOracleComp.runWith (oracle F) c i).support) : i≤z.2 := by
  induction c using ProbOracleComp.induction generalizing i with
  | pure x =>
    have e : z=(x,i) := by simpa using hz
    simp [e]
  | sample_bind j k ih =>
    rw [ProbOracleComp.runWith_sample_bind] at hz
    obtain ⟨a,_,ha⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact ih a i ha
  | query_bind q k ih =>
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,oracle,PMF.pure_bind] at hz
    exact (Nat.le_succ i).trans (ih _ _ hz)

theorem domination (F : ℕ → Word) (c : P) (i q : ℕ) (G : Set Word) :
    (ProbOracleComp.runWith (oracle F) c i).toOuterMeasure {z | z.2=i+q ∧ z.1∈G} ≤
      (ProbOracleComp.runWith pop c (some (transcript F i q))).toOuterMeasure {z | z.1∈G} := by
  classical
  induction c using ProbOracleComp.induction generalizing i q with
  | pure x =>
    simp only [ProbOracleComp.runWith_pure,PMF.toOuterMeasure_pure_apply,Set.mem_setOf_eq]
    split <;> simp_all
  | sample_bind j k ih =>
    simp only [ProbOracleComp.runWith_sample_bind,PMF.toOuterMeasure_bind_apply]
    apply tsum_le_tsum;intro a;exact mul_le_mul_right (ih a i q) _
  | query_bind request k ih =>
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,oracle,PMF.pure_bind]
    cases q with
    | zero =>
      have z : (ProbOracleComp.runWith (oracle F) (k (F (i+1))) (i+1)).toOuterMeasure
          {z | z.2=i+0 ∧ z.1∈G}=0 := by
        apply (PMF.toOuterMeasure_apply_eq_zero_iff ..).mpr
        apply Set.disjoint_left.mpr
        intro z hz bad
        have h := monotone F (k (F (i+1))) (i+1) z hz
        have k := bad.1
        omega
      rw [z];exact zero_le
    | succ q =>
      simp only [transcript,pop,StreamSessions.oracle,StreamSessions.step,if_pos rfl,ite_true,PMF.pure_bind]
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (F (i+1)) (i+1) q

open Classical in
noncomputable def game (A : Machine 1) (H : Word → Word) (w n : ℕ) :=
  (uniformWord w).bind fun k =>
    let f := current H n k
    (A.runWith (oracle f) (f 0) 0).map fun z => decide (z.2<n ∧ z.1∈HashStopping.good w H (f z.2))

noncomputable def mass (M : Machine) (A : Machine 1) (H : Word → Word) (w n q : ℕ) (k : Word) :=
  let y := current H n k q
  ((inverter M A w q).run y).toOuterMeasure (HashStopping.good w H y)

theorem point (M : Machine) (A : Machine 1) (H : Word → Word) (w n q : ℕ) (k : Word)
    (hk : k.length=w) (hq : q<n)
    (len : ∀ x : Word,x.length=w → (H x).length=w) (hash : ∀ x : Word,x.length=w → M.run x=PMF.pure (H x)) :
    let f := current H n k
    (A.runWith (oracle f) (f 0) 0).toOuterMeasure {z | z.2=q ∧ z.1∈HashStopping.good w H (f q)}
      ≤ mass M A H w n q k := by
  let f := current H n k
  let G := HashStopping.good w H (f q)
  have dom := domination f (A.machine.runOracle A.time (f 0)) 0 q G
  simp only [Nat.zero_add] at dom
  dsimp only [mass]
  rw [inverter_law M A H w n q k hk hq.le len hash,PMF.toOuterMeasure_map_apply]
  apply dom.trans
  apply measure_mono
  rintro ⟨x,st⟩ hx
  have hlen : x.length=w := hx.1
  change (pairOut x (enc st)).take w ∈ G
  simpa [pairOut,←hlen] using hx

theorem per_seed (M : Machine) (A : Machine 1) (H : Word → Word) (w n : ℕ) (k : Word) (hk : k.length=w)
    (len : ∀ x : Word,x.length=w → (H x).length=w) (hash : ∀ x : Word,x.length=w → M.run x=PMF.pure (H x)) :
    let f := current H n k
    (A.runWith (oracle f) (f 0) 0).toOuterMeasure {z | z.2<n ∧ z.1∈HashStopping.good w H (f z.2)}
      ≤ ∑ q ∈ Finset.range n, mass M A H w n q k := by
  let f := current H n k
  let d := A.runWith (oracle f) (f 0) 0
  let E (q : ℕ) : Set (Word × ℕ) := {z | z.2=q ∧ z.1∈HashStopping.good w H (f q)}
  have sub : {z : Word × ℕ | z.2<n ∧ z.1∈HashStopping.good w H (f z.2)} ⊆ ⋃ j : Fin n,E j.val := by
    intro z hz;exact Set.mem_iUnion.mpr ⟨⟨z.2,hz.1⟩,rfl,hz.2⟩
  calc _ ≤ d.toOuterMeasure (⋃ j : Fin n,E j.val) := measure_mono sub
       _ ≤ ∑' j : Fin n,d.toOuterMeasure (E j.val) := measure_iUnion_le _
       _ = ∑ j ∈ Finset.range n,d.toOuterMeasure (E j) := by rw [tsum_fintype];exact Fin.sum_univ_eq_sum_range (fun j => d.toOuterMeasure (E j)) n
       _ ≤ _ := Finset.sum_le_sum fun q hq => point M A H w n q k hk (Finset.mem_range.mp hq) len hash

theorem averaged (M : Machine) (A : Machine 1) (H : Word → Word) (w n : ℕ)
    (len : ∀ x : Word,x.length=w → (H x).length=w) (hash : ∀ x : Word,x.length=w → M.run x=PMF.pure (H x)) :
    game A H w n true ≤ ∑ q ∈ Finset.range n, HashStopping.avg w (mass M A H w n q) := by
  classical
  rw [game,PMF.bind_apply]
  calc _ ≤ ∑' k,uniformWord w k*(∑ q ∈ Finset.range n,mass M A H w n q k) := by
         apply tsum_le_tsum;intro k
         by_cases mem : k∈(uniformWord w).support
         · apply mul_le_mul_right
           rw [←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
           exact (by simpa [Set.preimage,Set.setOf_mem_eq] using per_seed M A H w n k (BitString.length_of_mem_support_uniformList mem) len hash)
         · simp [(PMF.apply_eq_zero_iff ..).mpr mem]
       _ = _ := by
         simp only [Finset.mul_sum,HashStopping.avg]
         generalize Finset.range n=S
         induction S using Finset.induction_on with
         | empty => simp
         | insert a S ha ih => simp only [Finset.sum_insert ha,tsum_add,ih]

theorem gain (M : Machine) (A : Machine 1) (H : Word → Word) (w n q : ℕ) :
    (inverter M A w q).solveProb (ChainIndex.inversion H w (n-q)) =
      (HashStopping.avg w (mass M A H w n q)).toReal := by
  rw [NumberKit.solveProb_eq,ChainIndex.inversion,NumberKit.tsum_map_mul]
  rfl

theorem secure (M : Machine) (A : Machine 1) (H : Word → Word) (w n s b : ℕ)
    (len : ∀ x : Word,x.length=w → (H x).length=w) (hash : ∀ x : Word,x.length=w → M.run x=PMF.pure (H x))
    (hard : ∀ j,1≤j → j≤n → ∀ B : Machine,WinBits s B.cost (B.solveProb (ChainIndex.inversion H w j)))
    (loss : (2:ℝ)^b*(∑ q ∈ Finset.range n, factor w q*M.cost^6 : ℕ) ≤ 2^s) :
    WinBits b A.cost (game A H w n true).toReal := by
  let a (q : ℕ) := HashStopping.avg w (mass M A H w n q)
  have small (q : ℕ) : a q ≤ 1 := by
    unfold a HashStopping.avg
    calc _ ≤ ∑' k,uniformWord w k * 1 := by
           apply tsum_le_tsum;intro k;apply mul_le_mul_right
           unfold mass
           apply le_trans (PMF.toOuterMeasure_mono _ (Set.subset_univ _))
           simp [PMF.toOuterMeasure_apply]
         _ = _ := by simp
  have fin (q : ℕ) : a q≠⊤ := ne_top_of_le_ne_top (by simp) (small q)
  have avg := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun q _ => fin q)) (averaged M A H w n len hash)
  change (game A H w n true).toReal ≤ (∑ q ∈ Finset.range n,a q).toReal at avg
  rw [ENNReal.toReal_sum (fun q _ => fin q)] at avg
  have term (q : ℕ) (hq : q∈Finset.range n) :
      (2:ℝ)^s*(a q).toReal ≤ ((factor w q*M.cost^6 : ℕ):ℝ)*A.cost := by
    have lt := Finset.mem_range.mp hq
    have Hq := hard (n-q) (by omega) (by omega) (inverter M A w q)
    unfold WinBits at Hq
    rw [gain] at Hq
    exact Hq.trans (by exact_mod_cast cost M A w q)
  have total := Finset.sum_le_sum term
  rw [←Finset.mul_sum,←Finset.sum_mul] at total
  push_cast at loss total
  unfold WinBits
  apply le_of_mul_le_mul_left (a := (2:ℝ)^s) _ (by positivity)
  calc _ ≤ 2^s*(2^b*(∑ q ∈ Finset.range n,(a q).toReal)) := by gcongr
       _ = 2^b*(2^s*∑ q ∈ Finset.range n,(a q).toReal) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left total (by positivity)
       _ = _ := (mul_assoc ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_right loss (by positivity)
end Foundations.ChainPrivate
