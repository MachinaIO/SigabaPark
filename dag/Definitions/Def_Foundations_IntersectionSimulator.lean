import Definitions.Def_Foundations_IntersectionBatch

/-! # Compiling the honest PSI simulator from its individual algorithms
The input routines are the one-session OPRF view simulator and the public
encoder of Alice's tags and Bob's unordered tag multiset. The compiled
machine runs the simulator u times on the proper identifier–tag pairs. The
loop bound includes all output lengths and accounts for the full description.
-/
namespace Foundations.IntersectionSimulator
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing RevocationTree.Batch
open IntersectionComputational IntersectionSessions SessionSplice IntersectionBatch

def framed {u m : ℕ} (header : View u m → Wd) (w : View u m) := MultiTapeTM.frame (header w)
def width (p : PRF.Params) (u v : ℕ) (S : Machine) :=
  S.time + (u+v)*p.outLen + 2*p.inLen+2*p.outLen+2

noncomputable def finish (p : PRF.Params) (u v : ℕ) (S H : Machine) :=
  Carry.onFirst H (capacity (width p u v S) (u+1))
noncomputable def batch {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen) (S H : Machine) :=
  (prep p ids).andThenLin (machine S (finish p u v S H) (width p u v S) u 1)
noncomputable def bound (p : PRF.Params) (u v : ℕ) (S H : Machine) :=
  let N := capacity (width p u v S) (u+1)
  500000*prepCost p u v*(MLoop.loopC (rotate N) (finish p u v S H) N u*S.cost^6)

theorem cost {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen) (S H : Machine) :
    (batch p ids S H).cost ≤ bound p u v S H :=
  (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (prep_cost p ids)) (machine_cost ..))

def request {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen)
    (z : Index u v → BitString p.outLen) (i : Fin u) := encodeTuple [PRF.funWord (ids (.inl i)),PRF.funWord (z (.inl i))]

theorem requests {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen) (z : Index u v → BitString p.outLen) :
    inputs (aliceWords ids) (leftTags z) = (List.ofFn id).map (request p ids z) := by
  apply List.ext_getElem
  · simp [inputs,aliceWords,leftTags]
  · intro i h1 h2
    simp [inputs,aliceWords,leftTags,request,List.getElem_zipWith]

theorem outputs (M : Machine) (xs : List Wd) (vs : List Wd) (hv : vs ∈ (allCalls M xs).support) :
    vs.length=xs.length ∧ ∀ w ∈ vs,w.length ≤ M.time := by
  induction xs generalizing vs with
  | nil => have := (PMF.mem_support_pure_iff [] vs).1 hv;subst vs;simp
  | cons x xs ih =>
    obtain ⟨w,hw,hv'⟩ := (PMF.mem_support_bind_iff ..).mp hv
    obtain ⟨tail,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv'
    obtain ⟨hl,hh⟩ := ih _ ht
    exact ⟨by simp [hl], fun v hv => (List.mem_cons.mp hv).elim (fun h => h ▸ ElGamalM.length_le_time_of_mem M x w hw) (hh v)⟩

theorem fold_calls {I : Type} (M : Machine) (req : I → Wd) (f : I → PMF Wd)
    (hf : ∀ i,M.run (req i) = f i) (is : List I) (t : Trace) :
    fold (fun i => extendTrace (f i)) is t = (allCalls M (is.map req)).map (t++·) := by
  induction is generalizing t with
  | nil => simp [fold,allCalls,PMF.pure_map]
  | cons i is ih =>
    simp only [fold,extendTrace,PMF.bind_map,List.map_cons,allCalls,PMF.map_bind,hf,Function.comp_def]
    congr 1;funext w;rw [ih,PMF.map_comp];simp [Function.comp_def,List.append_assoc]

theorem realizes {u v : ℕ} (p : PRF.Params) (ids : Index u v → BitString p.inLen) (overlap : Finset (Fin u))
    (sim : BitString p.inLen → BitString p.outLen → PMF Wd) (header : View u p.outLen → Wd) (S H : Machine)
    (hS : ∀ x y, S.run (encodeTuple [PRF.funWord x,PRF.funWord y]) = sim x y)
    (hH : ∀ z : Index u v → BitString p.outLen,H.run (flat z) =
      PMF.pure (header (IntersectionTagView.view overlap z))) :
    IntersectionOracle.Realizes p ids overlap (fun x y => extendTrace (sim x y)) (render (framed header))
      (batch p ids S H) := by
  intro z
  let req := request p ids z
  let xs := (List.ofFn id).map req
  let F := width p u v S
  have hlen : xs.length=u := by simp [xs]
  have htag : (flat z).length=(u+v)*p.outLen := PRF.funWord_length _
  have hall : ∀ w ∈ xs++[flat z],w.length ≤ F := by
    intro w hw
    rcases List.mem_append.mp hw with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      simp [req,request,F,width,encodeTuple_cons,encodeTuple_nil,PRF.funWord_length];omega
    · obtain rfl : w=flat z := by simpa using h
      dsimp [F,width];omega
  rw [batch,Machine.run_andThenLin,prep_run,PMF.pure_bind,requests]
  have hb := run_machine S (finish p u v S H) F xs [flat z] (by dsimp [F,width];omega) hall
  simp only [hlen,List.length_cons,List.length_nil] at hb
  change (machine S (finish p u v S H) F u 1).run (encodeTuple (xs++[flat z])) = _
  rw [hb]
  unfold post attach
  change _ = PMF.map (render (framed header)) (PMF.map (fun t => (IntersectionTagView.view overlap z,t)) (fold (fun i : Fin u => extendTrace (sim (ids (.inl i)) (z (.inl i)))) (List.ofFn id) []))
  rw [fold_calls S req _ (fun i => hS _ _) (List.ofFn id) [],PMF.map_comp,PMF.map_comp,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro vs hv
  obtain ⟨hl,hh⟩ := outputs S xs vs hv
  have hcap : (MultiTapeTM.frame (flat z) ++ encodeTuple vs).length ≤ capacity F (u+1) := by
    rw [← encodeTuple_cons]
    apply (Glue.length_encodeTuple_le _ F (by
      simp only [List.mem_cons,forall_eq_or_imp]
      exact ⟨by dsimp [F,width];omega,fun w hw => (hh w hw).trans (by dsimp [F,width];omega)⟩)).trans
    simp [capacity,hl,hlen]
  rw [finish,show [flat z] ++ vs = flat z::vs from rfl,encodeTuple_cons,Carry.run_onFirst _ _ _ _ hcap,hH z,PMF.pure_map]
  simp [framed,render,Function.comp_def]

end Foundations.IntersectionSimulator
