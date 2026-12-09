import Definitions.Def_Foundations_RevealTapeDriver
import Definitions.Def_Foundations_RSARevealResidues

/-! # Native masked reveal transcripts and RSA blinding rows
The raw oracle uses one word per permitted coordinate. A rejected coordinate
and an absent word both return the empty word. A leading one marks a response,
including when the opened preimage itself is empty. -/
namespace Foundations.RevealCoordinate
open Turing SigabaNeo Cslib Cslib.Probability.PMF RevealTapeDriver
open ThresholdFormulaLookup (Table lookup)

def rows {n : ℕ} (value : Fin n → W) (mark : Fin n → Bool) (is : List (Fin n)) : Table :=
  is.map fun i => (unary i.val,if mark i then [] else true::value i)

open Classical in
theorem readRows {n : ℕ} (value : Fin n → W) (mark : Fin n → Bool) (is : List (Fin n)) (q : W) :
    lookup q [] (rows value mark is) =
    if h : ∃ i∈is,q=unary i.val then (if mark (Classical.choose h) then [] else true::value (Classical.choose h))
    else [] := by
  classical
  have inj {i j : Fin n} (hi : unary i.val=unary j.val) : i=j := by
    apply Fin.ext;simpa [unary] using congrArg List.length hi
  have hit (j : Fin n) (hj : j∈is) : lookup (unary j.val) [] (rows value mark is)=
      (if mark j then [] else true::value j) := by
    induction is with
    | nil => simp at hj
    | cons a l ih =>
      change (if _ then _ else lookup _ [] (rows value mark l))=_
      by_cases h : j=a
      · subst j;simp
      · rw [if_neg (fun e => h (inj e))];exact ih (by simpa [h] using hj)
  split
  · rename_i h
    obtain ⟨hj,eq⟩ := Classical.choose_spec h
    exact (congrArg (fun w => lookup w [] (rows value mark is)) eq).trans (hit _ hj)
  · rename_i h
    clear hit
    induction is with
    | nil => rfl
    | cons a l ih =>
      change (if _ then _ else lookup _ [] (rows value mark l))=_
      rw [if_neg (fun e => h ⟨a,by simp,e⟩)]
      exact ih (fun ⟨i,hi,eq⟩ => h ⟨i,by simp [hi],eq⟩)

theorem fitRows {n : ℕ} (v : Fin n → W) (m : Fin n → Bool) (R : ℕ) (hv : ∀ i,(v i).length≤R) :
    Fits (R+1) (rows v m (List.finRange n)) := by
  intro z hz;obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  change (if m i then [] else true::v i).length≤R+1
  split <;> simp <;> have := hv i <;> omega

noncomputable def logged (reply : W → W) (q : Fin 1 × W) (l : List W) := PMF.pure (reply q.2,l++[q.2])

theorem atom {α : Type} (f g : W → W) (log : List W) (agree : ∀ q∈log,f q=g q)
    (P : ProbOracleComp (fun _ : Fin 1 × W => W) α) (x : α) (l : List W) :
    (ProbOracleComp.runWith (logged f) P l) (x,log)=(ProbOracleComp.runWith (logged g) P l) (x,log) := by
  induction P using ProbOracleComp.induction generalizing l with
  | pure => simp [ProbOracleComp.runWith_pure]
  | sample_bind n k ih => simp only [ProbOracleComp.runWith_sample_bind,PMF.bind_apply,ih]
  | query_bind q k ih =>
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,logged,PMF.pure_bind]
    by_cases h : q.2∈log
    · rw [agree q.2 h];exact ih _ _
    · have zero (v : W → W) (a : W) : (ProbOracleComp.runWith (logged v) (k a) (l++[q.2])) (x,log)=0 := by
        by_contra pos;apply h
        apply ProbOracleComp.runWith_invariant (logged v) (q.2∈·) _ (k a) (l++[q.2]) (by simp) x log pos
        rintro r st hs y st' hz;simp [logged] at hz;simp [hz.2,hs]
      rw [zero f,zero g]

theorem projection (A : Machine 1) (table : Table) (x : W) :
    (A.runWith (logged (fun q => lookup q [] table)) x []).map Prod.fst =
    (A.runWith (host table) x ()).map Prod.fst := by
  have eq := ProbOracleComp.runWith_map_state (logged (fun q => lookup q [] table)) (host table)
    (fun _ => ()) (by intro q l;simp [host,logged]) (A.machine.runOracle A.time x) []
  change (A.runWith _ x []).map _= A.runWith _ x () at eq
  rw [←eq,PMF.map_comp];rfl

theorem plantedMass (A : Machine 1) (N R : ℕ) (table : Table) (fit : Fits R table)
    (pre post y out : W) (hy : y.length≤N) (f : W → W) (log : List W)
    (agree : ∀ q∈log,f q=lookup q [] table) :
    (A.runWith (logged f) (pre++MultiTapeTM.frame y++post) []) (out,log) ≤
    ((planted A N R table pre post).run y) out := by
  rw [plant _ _ _ _ fit _ _ _ hy,←projection]
  change (ProbOracleComp.runWith _ _ _) _≤_
  rw [atom f _ log agree _ out [],PMF.map_apply]
  exact (ENNReal.le_tsum (a:=(out,log))).trans' (by simp;exact le_rfl)

noncomputable def rsaPublic {n k : ℕ} [NeZero n] (e : ℕ) (y : ZMod n) (z : Fin k → ZMod n)
    (m : Fin k → Bool) (wire : ZMod n → W) :=
  encodeTuple (List.ofFn (fun i => wire (RSARevealResidues.exposed e y z m i)))

theorem rsaTranscript {n k : ℕ} [NeZero n] (A : Machine 1) (R e : ℕ) (y : ZMod n)
    (z : Fin k → ZMod n) (m : Fin k → Bool) (wire : ZMod n → W) (hw : ∀ x,(wire x).length≤R) :
    let t := rows (wire ∘ z) m (List.finRange k)
    let x := rsaPublic e y z m wire
    (simulate A (R+1) t).run x=(A.runWith (logged (fun q => lookup q [] t)) x []).map Prod.fst := by
  dsimp only;exact (run A _ _ (fitRows (wire ∘ z) m R (fun _ => hw _)) _).trans (projection ..).symm
end Foundations.RevealCoordinate
