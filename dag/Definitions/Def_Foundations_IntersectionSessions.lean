import Definitions.Def_Foundations_IntersectionTagView
import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-! # Honest OPRF session views in private set intersection
Boneh–Shoup §12.9, pp. 511–512. A fresh execution can depend on the previous
transcript and on the shared PRF key. The client-side simulator is given only
the client's input, its tag, and the simulated past. Replacing u sessions costs
at most u times the per-session statistical error. The remaining term is the
advantage of a fixed schedule of u+v distinct PRF oracle queries.
-/
namespace Foundations.IntersectionSessions
open SigabaNeo Cslib Cslib.Probability
open scoped ENNReal
abbrev Word := List Bool
abbrev Trace := List Word
abbrev View (u m : ℕ) := (Fin u → BitString m) × Multiset (BitString m)

noncomputable def fold {I : Type} (session : I → Trace → PMF Trace) : List I → Trace → PMF Trace
  | [],t => PMF.pure t
  | i::is,t => (session i t).bind (fold session is)

theorem hybrid {I : Type} (a b : I → Trace → PMF Trace) (ε : ℝ≥0∞)
    (h : ∀ i t, CloseTo (a i t) (b i t) ε) (is : List I) (t : Trace) :
    CloseTo (fold a is t) (fold b is t) (is.length*ε) := by
  induction is generalizing t with
  | nil => simpa [fold] using CloseTo.refl (PMF.pure t)
  | cons i is ih =>
    simpa only [fold,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm] using
      (h i t).bind (fun t' _ => ih t')

/-- The explicitly enumerated oracle calls on fixed-length identifiers. -/
def ask {n m : ℕ} : (t : ℕ) → (Fin t → BitString n) →
    ProbOracleComp (fun _ : Fin 1 × Word => Word) (Fin t → BitString m)
  | 0,_ => pure Fin.elim0
  | t+1,ids => do
    let ans ← ProbOracleComp.query (spec := fun _ : Fin 1 × Word => Word) (0,PRF.funWord (ids 0))
    let tail ← ask t (fun i => ids i.succ)
    pure (Fin.cons (PRF.wordFun m ans) tail)

theorem answers {n m : ℕ} (t : ℕ) (ids : Fin t → BitString n) (f : PRF.Funs n m)
    (g : Word → PMF Word) (hg : ∀ x, g (PRF.funWord x) = PMF.pure (PRF.funWord (f x))) :
    ProbOracleComp.runWith (PRF.evalOracle n g) (ask (m := m) t ids) () =
      PMF.pure (f ∘ ids,()) := by
  induction t with
  | zero =>
    change PMF.pure (Fin.elim0,()) = _
    rw [show (Fin.elim0 : Fin 0 → BitString m) = f ∘ ids from funext (fun i => i.elim0)]
  | succ t ih =>
    simp only [ask,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,ProbOracleComp.runWith_query,
      PRF.evalOracle,PRF.funWord_length,ite_true,hg,PMF.pure_map,PMF.pure_bind,ih,PRF.wordFun_funWord]
    congr 2
    funext j
    exact Fin.cases rfl (fun i => rfl) j

abbrev Index (u v : ℕ) := Fin u ⊕ Fin v
def schedule {u v n : ℕ} (ids : Index u v → BitString n) (i : Fin (u+v)) := ids (finSumFinEquiv.symm i)

noncomputable def oracle {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen)
    (overlap : Finset (Fin u)) (process : View u p.outLen → PMF (View u p.outLen × Trace))
    (law : PMF (Word → PMF Word)) :=
  law.bind fun g => (ProbOracleComp.runWith (PRF.evalOracle p.inLen g)
    (ask (m := p.outLen) (u+v) (schedule ids)) ()).bind fun z =>
      process (IntersectionTagView.view overlap (z.1 ∘ finSumFinEquiv))

noncomputable def attach {u m : ℕ} (v : View u m) (s : Fin u → Trace → PMF Trace) :=
  (fold s (List.ofFn id) []).map fun t => (v,t)

noncomputable def post {u n m : ℕ} (alice : Fin u → BitString n)
    (sim : BitString n → BitString m → Trace → PMF Trace) (v : View u m) :=
  attach v (fun i => sim (alice i) (v.1 i))

noncomputable def real {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen)
    (overlap : Finset (Fin u)) (F : Word → PRF.Funs p.inLen p.outLen)
    (session : Word → BitString p.inLen → Trace → PMF Trace) :=
  (uniformWord p.keyLen).bind fun k =>
    attach (IntersectionTagView.view overlap (F k ∘ ids)) (fun i => session k (ids (.inl i)))

noncomputable def simulator {u n : ℕ} (v m : ℕ) (overlap : Finset (Fin u))
    (alice : Fin u → BitString n) (sim : BitString n → BitString m → Trace → PMF Trace) :=
  (IntersectionTagView.simulation v m overlap).bind (post alice sim)

theorem fixed {u v n m : ℕ} (ids : Index u v → BitString n) (f : PRF.Funs n m) :
    (f ∘ schedule ids) ∘ finSumFinEquiv = f ∘ ids := by funext i; simp [schedule]

theorem ideal_law {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen) (hi : Function.Injective ids)
    (overlap : Finset (Fin u)) (sim : BitString p.inLen → BitString p.outLen → Trace → PMF Trace) :
    oracle p ids overlap (post (ids ∘ Sum.inl) sim) (PRF.idealFun p) =
      simulator v p.outLen overlap (ids ∘ Sum.inl) sim := by
  have h : IntersectionTagView.ideal p.outLen overlap ids = IntersectionTagView.simulation v p.outLen overlap := by
    unfold IntersectionTagView.ideal IntersectionTagView.simulation
    rw [← Probability.PMF.uniformOfFintype_map_comp (R := BitString p.outLen) hi,PMF.map_comp];rfl
  rw [simulator,← h,IntersectionTagView.ideal,oracle,PRF.idealFun,PMF.bind_map,PMF.bind_map]
  congr 1
  funext f
  simp only [Function.comp_apply]
  rw [answers _ _ f (PRF.applyFun f) (by intro x;simp [PRF.applyFun,PRF.wordFun_funWord]),PMF.pure_bind,fixed]

theorem real_hybrid {u v : ℕ} (p : PRF.Params) (I : Impl PRF.sig)
    (ids : Index u v → BitString p.inLen) (overlap : Finset (Fin u)) (F : Word → PRF.Funs p.inLen p.outLen)
    (eval : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x, PRF.eval p I k (PRF.funWord x) =
      PMF.pure (PRF.funWord (F k x))) (session : Word → BitString p.inLen → Trace → PMF Trace)
    (sim : BitString p.inLen → BitString p.outLen → Trace → PMF Trace) (ε : ℝ≥0∞)
    (hs : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x t, CloseTo (session k x t) (sim x (F k x) t) ε) :
    CloseTo (real p ids overlap F session) (oracle p ids overlap (post (ids ∘ Sum.inl) sim)
      (PRF.realFun p I)) (u*ε) := by
  rw [real,oracle,PRF.realFun,PMF.bind_map]
  apply CloseTo.bind_right
  intro k hk
  simp only [Function.comp_apply]
  rw [answers _ _ _ _ (eval k hk),PMF.pure_bind,fixed]
  apply CloseTo.map
  simpa [IntersectionTagView.view,Function.comp_def] using hybrid (fun i => session k (ids (.inl i)))
    (fun i => sim (ids (.inl i)) (F k (ids (.inl i)))) ε (fun i t => hs k hk _ t)
      (List.ofFn (id : Fin u → Fin u)) []

noncomputable def decision {V : Type} (encode : V → Word) (A : Machine) (law : PMF V) :=
  law.bind fun v => A.run (encode v)

/-- For a fixed key, the server's simulator needs only the number of sessions,
apart from Bob's own input and key. Both kernels receive the past transcript. -/
theorem server {n : ℕ} (alice : List (BitString n)) (k : Word)
    (session : Word → BitString n → Trace → PMF Trace) (sim : Word → Trace → PMF Trace)
    (ε : ℝ≥0∞) (hs : ∀ x t, CloseTo (session k x t) (sim k t) ε) :
    CloseTo (fold (session k) alice []) (fold (fun _ : Unit => sim k) (List.replicate alice.length ()) [])
      (alice.length*ε) := by
  have he (t : Trace) : fold (fun _ : BitString n => sim k) alice t =
      fold (fun _ : Unit => sim k) (List.replicate alice.length ()) t := by
    induction alice generalizing t with
    | nil => rfl
    | cons a as ih => simp [fold,List.replicate_succ,funext ih]
  rw [← he]
  exact hybrid _ _ ε hs alice []

theorem client {u v : ℕ} (p : PRF.Params) (I : Impl PRF.sig)
    (ids : Index u v → BitString p.inLen) (hi : Function.Injective ids) (overlap : Finset (Fin u))
    (F : Word → PRF.Funs p.inLen p.outLen)
    (eval : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x, PRF.eval p I k (PRF.funWord x) =
      PMF.pure (PRF.funWord (F k x))) (session : Word → BitString p.inLen → Trace → PMF Trace)
    (sim : BitString p.inLen → BitString p.outLen → Trace → PMF Trace) (ε : ℝ) (hε : 0 ≤ ε)
    (hs : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x t,
      CloseTo (session k x t) (sim x (F k x) t) (ENNReal.ofReal ε))
    (encode : View u p.outLen × Trace → Word) (A : Machine) :
    let accept := fun law => prob (decision encode A law) (· = [true])
    let test := fun law => accept (oracle p ids overlap (post (ids ∘ Sum.inl) sim) law)
    |accept (real p ids overlap F session) - accept (simulator v p.outLen overlap (ids ∘ Sum.inl) sim)| ≤
      u*ε + |test (PRF.realFun p I) - test (PRF.idealFun p)| := by
  dsimp only
  rw [← ideal_law p ids hi overlap sim]
  have hh := (real_hybrid p I ids overlap F eval session sim _ hs).bind_left (fun v => A.run (encode v))
  have he : ENNReal.ofReal ((u : ℝ)*ε) = (u : ℝ≥0∞)*ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_mul (by positivity)];simp
  rw [← he] at hh
  have hb := CloseTo.abs_toReal_sub_le (by positivity : 0 ≤ (u : ℝ)*ε) hh {w | w = [true]}
  exact (abs_sub_le _ _ _).trans (add_le_add hb le_rfl)

end Foundations.IntersectionSessions
