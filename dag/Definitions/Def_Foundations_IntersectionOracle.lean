import Definitions.Def_Foundations_IntersectionSessions
import Definitions.Def_Foundations_PRFOutputBlocksReduction

/-! # Costed fixed-schedule oracle reduction for PSI client privacy
Boneh–Shoup §12.9, pp. 511–512. The postprocessing machine receives the
framed concatenation of the u+v tags and produces an encoded simulated
session view. Its individual cost is charged along with the decision machine.
Only its behavior on valid response vectors is specified.
-/
namespace Foundations.IntersectionOracle
open SigabaNeo Cslib IntersectionSessions PRFOutputBlocks
open scoped ENNReal

def embedding {u v n : ℕ} (ids : Index u v → BitString n) (hi : Function.Injective ids) :
    Fin (u+v) ↪ BitString n := ⟨schedule ids,hi.comp finSumFinEquiv.symm.injective⟩

def packed {u v : ℕ} (p : PRF.Params) (z : Index u v → BitString p.outLen) :=
  PRG.challengeWord (params 0 p (u+v)) (PRF.funWord (flattenEquiv (u+v) p.outLen (z ∘ finSumFinEquiv.symm)))

def Realizes {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen) (overlap : Finset (Fin u))
    (sim : BitString p.inLen → BitString p.outLen → Trace → PMF Trace)
    (encode : View u p.outLen × Trace → List Bool) (P : Machine) :=
  ∀ z : Index u v → BitString p.outLen, P.run (packed p z) = (post (ids ∘ Sum.inl) sim (IntersectionTagView.view overlap z)).map encode

noncomputable def solver {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen)
    (hi : Function.Injective ids) (P A : Machine) :=
  Reduction.red 0 p (u+v) (embedding ids hi) (P.andThenLin A)

noncomputable def overhead {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen)
    (hi : Function.Injective ids) (P : Machine) :=
  Reduction.factor 0 p (u+v) (embedding ids hi) * (500000*P.cost)

theorem cost {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen)
    (hi : Function.Injective ids) (P A : Machine) :
    (solver p ids hi P A).cost ≤ overhead p ids hi P * A.cost := by
  unfold solver overhead
  rw [Nat.mul_assoc]
  exact (Reduction.red_cost ..).trans (Nat.mul_le_mul_left _ (Machine.cost_andThenLin_le_mul ..))

private theorem collected {n m : ℕ} (p : PRF.Params) (hn : p.inLen = n)
    (g : List Bool → PMF (List Bool)) (f : BitString n → BitString m)
    (hg : ∀ x, g (PRF.funWord x) = PMF.pure (PRF.funWord (f x))) (xs : List (BitString n)) :
    collect p g (xs.map PRF.funWord) = PMF.pure ((xs.map (PRF.funWord ∘ f)).flatten) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [collect,PRF.evalOracle,hn,PRF.funWord_length,hg,ih]

theorem machine {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen)
    (hi : Function.Injective ids) (overlap : Finset (Fin u))
    (sim : BitString p.inLen → BitString p.outLen → Trace → PMF Trace)
    (encode : View u p.outLen × Trace → List Bool) (P A : Machine) (hp : Realizes p ids overlap sim encode P)
    (g : List Bool → PMF (List Bool)) (f : PRF.Funs p.inLen p.outLen)
    (hg : ∀ x, g (PRF.funWord x) = PMF.pure (PRF.funWord (f x))) :
    (solver p ids hi P A).runWith (PRF.evalOracle p.inLen g) (PRF.paramsWord p) () =
    (decision encode A (post (ids ∘ Sum.inl) sim (IntersectionTagView.view overlap (f ∘ ids)))).map (·,()) := by
  have good : Reduction.good p g := by
    intro x hx y hy
    have hh : PRF.funWord (PRF.wordFun p.inLen x) = x := by
      rw [← hx];exact PRF.funWord_wordFun _
    rw [← hh,hg,PMF.mem_support_pure_iff] at hy
    subst y;exact (PRF.funWord_length _).le
  rw [solver,Reduction.machine_run _ _ _ _ _ _ good]
  let xs := List.ofFn (schedule ids)
  have he : points (embedding ids hi) = xs.map PRF.funWord := by simp [xs,points,embedding,List.map_ofFn] <;> rfl
  rw [he,collected p rfl g f hg xs,PMF.pure_bind,Machine.run_andThenLin]
  have hd : PRG.challengeWord (params 0 p (u+v)) (List.flatten (xs.map (PRF.funWord ∘ f))) =
      packed p (f ∘ ids) := by simp [packed,flatten_eq,xs,List.map_ofFn,schedule,Function.comp_def]
  rw [hd,hp _,PMF.bind_map]
  rfl

theorem experiment {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen)
    (hi : Function.Injective ids) (overlap : Finset (Fin u))
    (sim : BitString p.inLen → BitString p.outLen → Trace → PMF Trace)
    (encode : View u p.outLen × Trace → List Bool) (P A : Machine) (hp : Realizes p ids overlap sim encode P)
    (law : PMF (List Bool → PMF (List Bool))) (h : ∀ g ∈ law.support, ∃ f : PRF.Funs p.inLen p.outLen,
      ∀ x, g (PRF.funWord x) = PMF.pure (PRF.funWord (f x))) :
    outputsOne (PRF.prfExp p law (solver p ids hi P A)) =
      prob (decision encode A (oracle p ids overlap (post (ids ∘ Sum.inl) sim) law)) (· = [true]) := by
  have he : PRF.prfExp p law (solver p ids hi P A) =
      (decision encode A (oracle p ids overlap (post (ids ∘ Sum.inl) sim) law)).map (·,()) := by
    rw [PRF.prfExp,decision,oracle,PMF.bind_bind,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro g hg
    obtain ⟨f,hf⟩ := h g hg
    rw [answers _ _ f g hf,PMF.pure_bind,fixed,machine p ids hi overlap sim encode P A hp g f hf]
    rfl
  rw [he,outputsOne,prob,PMF.toOuterMeasure_map_apply];rfl

theorem privacy {u v : ℕ} (p : PRF.Params) (I : Impl PRF.sig) (hprf : PRF.Secure p I)
    (ids : Index u v → BitString p.inLen) (hi : Function.Injective ids) (overlap : Finset (Fin u))
    (F : List Bool → PRF.Funs p.inLen p.outLen)
    (eval : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x, PRF.eval p I k (PRF.funWord x) =
      PMF.pure (PRF.funWord (F k x))) (session : List Bool → BitString p.inLen → Trace → PMF Trace)
    (sim : BitString p.inLen → BitString p.outLen → Trace → PMF Trace) (ε : ℝ) (hε : 0 ≤ ε)
    (hs : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x t,
      Cslib.Probability.CloseTo (session k x t) (sim x (F k x) t) (ENNReal.ofReal ε))
    (encode : View u p.outLen × Trace → List Bool) (P A : Machine) (hp : Realizes p ids overlap sim encode P) :
    let accept := fun law => prob (decision encode A law) (· = [true])
    |accept (real p ids overlap F session) - accept (simulator v p.outLen overlap (ids ∘ Sum.inl) sim)| ≤
      u*ε + Real.sqrt ((overhead p ids hi P : ℝ)*A.cost / 2^p.secBits) := by
  apply (client p I ids hi overlap F eval session sim ε hε hs encode A).trans
  apply add_le_add le_rfl
  have hr := experiment p ids hi overlap sim encode P A hp (PRF.realFun p I) (by
    intro g hg
    obtain ⟨k,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    exact ⟨F k,eval k hk⟩)
  have hi' := experiment p ids hi overlap sim encode P A hp (PRF.idealFun p) (by
    intro g hg
    obtain ⟨f,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    exact ⟨f,by intro x;simp [PRF.applyFun,PRF.wordFun_funWord]⟩)
  dsimp only
  rw [← hr,← hi']
  have h := hprf (solver p ids hi P A)
  unfold IndistBits at h
  have hc : ((solver p ids hi P A).cost : ℝ) ≤ (overhead p ids hi P : ℝ)*A.cost := by exact_mod_cast cost p ids hi P A
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,le_div_iff₀ (by positivity),mul_comm]
  exact h.trans hc

end Foundations.IntersectionOracle
