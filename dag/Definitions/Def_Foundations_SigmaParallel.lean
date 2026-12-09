import Definitions.Def_Foundations_GQCost
import Definitions.Def_Foundations_IDTranscriptError
import Definitions.Def_Foundations_SigmaCompose

/-! # Compiling two independent branches of a Sigma conversation

For the shared challenge of Theorem 19.18, the caller supplies the two
encoded branch inputs. The tape program runs both algorithms with independent
coins and returns their framed answers in branch order. Either input can
contain a copy of the challenge. The four widths are the public lengths of both branch inputs and outputs. -/
namespace Foundations.SigmaParallel
open SigabaNeo SigabaNeo.Tape Cslib RSAHashStages RSAHashWires ShamirRoot GQTape MerkleBounds

abbrev W := List Bool
def stage (M : Machine) : Stage := ⟨M,M.cost,le_rfl⟩
noncomputable def parallel (u v r s : ℕ) (M N : Machine) : Stage :=
  seq (save [u,v] (.reg 0) (stage M))
    (seq (save [r,u,v] (.reg 2) (stage N))
      (route [s,r,u,v] (pairArg 1 0)))

theorem run (u v r s : ℕ) (M N : Machine) (x y : W) (hx : x.length=u) (hy : y.length=v)
    (hr : ∀ a∈(M.run x).support,a.length=r) (hs : ∀ b∈(N.run y).support,b.length=s) :
    (parallel u v r s M N).M.run (encodeTuple [x,y]) =
      SigmaCompose.pair (M.run x) (N.run y) (fun a b => encodeTuple [a,b]) := by
  have firstRun := save_law [u,v] (.reg 0) (stage M) [x,y] (by simp [hx,hy])
  simp only [eval,List.getElem?_cons_zero,Option.getD_some] at firstRun
  rw [parallel,seq,Machine.run_andThenLin,firstRun,PMF.bind_map,SigmaCompose.pair]
  apply RSATDF.MachAssembly.bind_congr_support
  intro a ha
  have next := save_law [r,u,v] (.reg 2) (stage N) [a,x,y] (by simp [hr a ha,hx,hy])
  simp only [eval,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] at next
  simp only [Function.comp_apply]
  rw [seq,Machine.run_andThenLin,next,PMF.bind_map]
  change _ = (N.run y).bind _
  apply RSATDF.MachAssembly.bind_congr_support
  intro b hb
  have last := route_run [s,r,u,v] (pairArg 1 0) [b,a,x,y] (by simp [hr a ha,hs b hb,hx,hy])
  simpa [pairArg,eval] using last

open scoped ENNReal

theorem pair_error {A B D : Type} (μ μ' : PMF A) (ν ν' : PMF B) (pack : A → B → D)
    (δ ε : ℝ≥0∞) (hμ : IDTranscriptError.Close μ μ' δ) (hν : IDTranscriptError.Close ν ν' ε) :
    IDTranscriptError.Close (SigmaCompose.pair μ ν pack) (SigmaCompose.pair μ' ν' pack) (δ+ε) := by
  intro f hf
  simp only [SigmaCompose.pair,NumberKit.tsum_bind_mul,NumberKit.tsum_map_mul]
  let k := fun a => ∑' b,ν' b * f (pack a b)
  have hk (a : A) : k a≤1 := Split.tsum_mul_le_one _ _ (fun b => hf _)
  calc
    _ ≤ ∑' a, μ a * (k a + ε) := tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hν (fun b => f (pack a b)) (fun b => hf _)) zero_le)
    _ = (∑' a,μ a*k a)+ε := Split.tsum_mul_add_const ..
    _ ≤ ((∑' a,μ' a*k a)+δ)+ε := add_le_add (hμ k hk) le_rfl
    _ = _ := add_assoc ..

/-- Fixed-challenge simulations of an AND transcript accumulate the two
component errors against every bounded test on the pair of answers. -/
theorem simulation (u v r s : ℕ) (M N : Machine) (x y : W) (hx : x.length=u) (hy : y.length=v)
    (hr : ∀ a∈(M.run x).support,a.length=r) (hs : ∀ b∈(N.run y).support,b.length=s)
    (realL realR : PMF W) (δ ε : ℝ≥0∞)
    (hl : IDTranscriptError.Close realL (M.run x) δ) (hq : IDTranscriptError.Close realR (N.run y) ε) :
    IDTranscriptError.Close (SigmaCompose.pair realL realR (fun a b => encodeTuple [a,b]))
      ((parallel u v r s M N).M.run (encodeTuple [x,y])) (δ+ε) := by
  rw [run u v r s M N x y hx hy hr hs]
  exact pair_error _ _ _ _ _ _ _ hl hq

structure Args where
  u : ℕ
  v : ℕ
  r : ℕ
  s : ℕ
  M : Machine
  N : Machine
def size (i : Args) := i.u+i.v+i.r+i.s+i.M.cost+i.N.cost

theorem uniform : ∃ K d : ℕ, ∀ i : Args, (parallel i.u i.v i.r i.s i.M i.N).M.cost ≤ K*(size i+1)^d := by
  have hu : Poly size Args.u := linear (fun i => by unfold size;omega)
  have hv : Poly size Args.v := linear (fun i => by unfold size;omega)
  have hr : Poly size Args.r := linear (fun i => by unfold size;omega)
  have hs : Poly size Args.s := linear (fun i => by unfold size;omega)
  have hm : Poly size (fun i => (stage i.M).bound) := linear (fun i => by unfold size stage;dsimp;omega)
  have hn : Poly size (fun i => (stage i.N).bound) := linear (fun i => by unfold size stage;dsimp;omega)
  have h : Poly size (fun i => (parallel i.u i.v i.r i.s i.M i.N).bound) := by
    unfold parallel
    apply GQCost.sqStage (GQCost.sv _ _ _ ?_ ?_ hm) (GQCost.sqStage (GQCost.sv _ _ _ ?_ ?_ hn) (GQCost.rt _ _ ?_ ?_))
    all_goals simp only [bytes,width,pairArg,tuple,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  exact h.of_le (fun i => Stage.cost _)

end Foundations.SigmaParallel
