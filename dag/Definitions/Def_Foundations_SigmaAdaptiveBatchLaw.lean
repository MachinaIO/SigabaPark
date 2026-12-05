import Definitions.Def_Foundations_SigmaAdaptiveBatch

namespace Foundations.SigmaAdaptiveBatchLaw
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ShamirRoot Yao.PrepWriter Cascade.PacketRoute
open SigmaAdaptiveBatch SigmaAdaptiveQueue SigmaSessionInitTape SigmaAdaptiveHandoff SigmaAdaptiveStop IDNamedFork SigmaReplayTapeLayout
structure Input where
  coins : List Bool
  verifier : List Bool
  probes : List Bool
  nominations : List Bool
  records : List Bool
def fields (u : Input) := [u.coins,u.verifier,u.probes,u.nominations,u.records]
def envOf (u : Input) := env (GlueP.ld [1,2,3,4,5] (fields u))
structure Layout (i : Config) (h : ℕ) (A : Machine 1) (x : List Bool) (v : Fin i.B → C h)
    (flags : Fin i.B → Bool) (records : Fin i.B → List Bool) (u : Input) : Prop where
  cg : u.coins.length=i.g
  vpack : u.verifier=full v
  nwidth : i.B*h=i.n
  mark : ∀ j : Fin i.B,∀ k ≤ i.g,hd (u.probes.drop (j.val*(i.g+1)+k))=marked A x u.coins v j k
  flag : ∀ j : Fin i.B,((u.nominations.drop j.val).take 1)=[flags j]
  record : ∀ j : Fin i.B,(u.records.drop (j.val*i.record)).take i.record=records j
  width : ∀ j,(records j).length=i.record
variable {i : Config} {h : ℕ} {A : Machine 1} {x : List Bool} {v : Fin i.B → C h} {flags : Fin i.B → Bool} {records : Fin i.B → List Bool} {u : Input}
theorem one (lay : Layout i h A x v flags records u) (j : Fin i.B) (b : Bool) :
    let r := rowOf i A x u.coins v j (flags j) (records j)
    (track i.g i.n h i.record j.val b).value (envOf u)=if b then [r.1] else r.2 := by
  intro r
  let e := envOf u
  have bit (k : ℕ) (mem : k∈List.range (i.g+1)) : hd ((e 3).drop (j.val*(i.g+1)+k))=marked A x u.coins v j k := by
    have small : k ≤ i.g := by simpa using mem
    simpa [e,envOf,fields,env,port,GlueP.ld,GlueP.updApp] using lay.mark j k small
  have el : j.val*h ≤ i.n := lay.nwidth ▸ Nat.mul_le_mul_right _ j.isLt.le
  have vl := (SigmaReplayTapeLayout.width v).trans lay.nwidth
  unfold track
  rw [select_value _ _ _ _ _ (marked A x u.coins v j) bit]
  unfold selectVal
  rw [←lay.cg]
  change (match stop A x u.coins v j with | some k => _ | none => _)=_
  cases st : stop A x u.coins v j with
  | none =>
    cases b <;> simp [r,rowOf,SigmaAdaptiveStop.row,st,payload,value_tuple,slice,lit,e,envOf,fields,env,port,GlueP.ld,GlueP.updApp,
      SigmaAdaptiveSplice.job,lay.cg,lay.nwidth,lay.record j]
  | some k =>
    have le := (SigmaAdaptiveStop.first A x u.coins v j k st).1
    cases b <;> simp [r,rowOf,SigmaAdaptiveStop.row,st,payload,value_tuple,slice,lit,e,envOf,fields,env,port,GlueP.ld,GlueP.updApp,prior,
      SigmaAdaptiveSplice.job,lay.cg,lay.nwidth,lay.vpack,vl,Nat.min_eq_left el,
      Nat.min_eq_left (lay.cg ▸ le : k ≤ i.g),lay.flag j,lay.record j]
theorem prepare (lay : Layout i h A x v flags records u) (N : ℕ) (fit : (encodeTuple (fields u)).length ≤ N) :
    let xs := List.ofFn fun j => rowOf i A x u.coins v j (flags j) (records j)
    (initializer N i.g i.n h i.record i.B).M.run (encodeTuple (fields u))=PMF.pure (inp xs) := by
  intro xs
  let row := fun j : Fin i.B => rowOf i A x u.coins v j (flags j) (records j)
  let e := envOf u
  have gatherEq (b : Bool) :
      (gather (fun j => track i.g i.n h i.record j b) (List.range i.B)).value e=
        (List.ofFn fun j : Fin i.B => if b then [(row j).1] else (row j).2).flatten := by
    rw [gather_value,List.flatMap_def]
    apply congrArg List.flatten
    apply List.ext_getElem
    · simp
    · intro k hx hy
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      exact one lay ⟨k,by simpa using hy⟩ b
  rw [initializer,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl fit]
  apply congrArg PMF.pure
  change (writer i.g i.n h i.record i.B).value e=_
  simp only [writer,value_tuple,List.map_cons,List.map_nil,gatherEq,ite_true,Bool.false_eq_true,ite_false]
  have flat (s : List Bool) : (s.map fun b => [b]).flatten=s := by induction s <;> simp [*]
  have eq : (List.ofFn fun j : Fin i.B => [(row j).1])=(List.ofFn fun j : Fin i.B => (row j).1).map (fun b => [b]) := by simp only [List.map_ofFn,Function.comp_def]
  rw [eq,flat]
  simp only [inp,bits,data,xs,row,List.map_ofFn,Function.comp_def]
theorem run (lay : Layout i h A x v flags records u) (N : ℕ) (fit : (encodeTuple (fields u)).length ≤ N) (pos : 0 < i.B) :
    let xs := List.ofFn fun j => rowOf i A x u.coins v j (flags j) (records j)
    (SigmaAdaptiveBatch.machine i N h).run (encodeTuple (fields u))=
      (SigmaReplayLoop.iterate (SigmaReplayLoop.step (slot i) i.a (kernel i)) i.K
        (SigmaSessionQueue.load i.B (slot i) i.a (selected xs))).map SigmaReplayQueue.pack := by
  intro xs
  rw [SigmaAdaptiveBatch.machine,Machine.run_andThenLin,prepare lay N fit,PMF.pure_bind]
  exact SigmaAdaptiveHandoff.run i A x u.coins v flags records pos lay.cg lay.nwidth lay.width
end Foundations.SigmaAdaptiveBatchLaw
