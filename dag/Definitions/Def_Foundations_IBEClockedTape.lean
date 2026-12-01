import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import Definitions.Def_Foundations_IBEAdaptiveROM
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds

/-! # Presampling the ROM of a clocked adaptive IBE adversary
Each physical oracle call consumes one seed, even on a cache hit or a
malformed request. The three channels share one identity table. -/
namespace Foundations.IBEClockedTape
open SigabaNeo Cslib ROM IBEAdaptiveROM
variable (p : IBE.Params) (D : Domain p) (impl : SigabaNeo.Impl IBE.sig)
def read (h : ROM.Params) (seed : Word) (pub : Bool) (x : Word) (s : ROM.State) :=
  let t := record pub s x
  if x.length≤h.maxInput then match s.table.lookup x with
    | some d => (d,t)
    | none => (seed,program t x seed)
  else ([],t)
theorem read_law (h : ROM.Params) (pub : Bool) (x : Word) (s : ROM.State) :
    (uniformWord h.outLen).map (fun d => read h d pub x s)=hash h pub x s := by
  by_cases valid : x.length≤h.maxInput
  · cases hit : s.table.lookup x with
    | none => rw [hash_fresh _ _ _ _ valid hit];simp [read,valid,hit]
    | some v => rw [hash_hit _ _ _ _ _ valid hit];simp only [read,valid,ite_true,hit];exact PMF.map_const ..
  · simp only [read,ROM.hash,valid,ite_false];exact PMF.map_const ..
abbrev S := IBEAdaptiveROM.State
noncomputable def serve (b : Bool) (keys : Word × Word) (seed : Word) (q : Fin 3 × Word) (s : S) : PMF (Word × S) :=
  Fin.lastCases
    (let r := read D.rom seed true q.2 s.2; PMF.pure (r.1,s.1,r.2))
    (fun j =>
      if j=IBE.keyOp then
        if q.2.length≤D.rom.maxInput ∧ q.2∉s.1.targets then
          let r := read D.rom seed false q.2 s.2
          (IBE.keyGen p impl keys.2 r.1).map fun sk => (sk,{s.1 with keyed := s.1.keyed++[q.2]},r.2)
        else PMF.pure ([],s)
      else match IBE.parseSS q.2 with
        | some (i,x,_,y) =>
          if s.1.challenged=false ∧ i.length≤D.rom.maxInput ∧ i∉s.1.keyed ∧
            IBE.IsMsg p x ∧ IBE.IsMsg p y ∧ x.length=y.length then
            let r := read D.rom seed false i s.2
            (IBE.enc p impl keys.1 r.1 (if b then y else x)).map fun ct => (ct,{s.1 with targets := [i], challenged := true},r.2)
          else PMF.pure ([],s)
        | none => PMF.pure ([],s)) q.1
noncomputable def online (b : Bool) (keys : Word × Word) (q : Fin 3 × Word) : StateT S PMF Word :=
  Fin.lastCases (liftGame (hash D.rom true q.2)) (fun i => handler p D impl keys b (i,q.2)) q.1
theorem local_law (b : Bool) (keys : Word × Word) (q : Fin 3 × Word) (s : S) :
    (uniformWord D.rom.outLen).bind (fun d => serve p D impl b keys d q s)=online p D impl b keys q s := by
  obtain ⟨ch,x⟩ := q
  refine Fin.lastCases ?_ (fun i => ?_) ch
  · simp only [serve,online,Fin.lastCases_last,liftGame,←read_law,PMF.map_comp,PMF.map,PMF.bind_bind,Function.comp_def,PMF.pure_bind]
  · simp only [serve,online,Fin.lastCases_castSucc,handler]
    by_cases hi : i=IBE.keyOp
    · simp only [hi,ite_true]
      split
      · rw [key,←read_law,PMF.bind_map];rfl
      · exact PMF.bind_const ..
    · simp only [hi,ite_false]
      cases e : IBE.parseSS x with
      | none => simp [e,PMF.bind_const]
      | some v =>
        obtain ⟨i,x,j,y⟩ := v
        simp only
        split
        · rw [challenge,←read_law,PMF.bind_map];rfl
        · exact PMF.bind_const ..
noncomputable def saved (b : Bool) (keys : Word × Word) (A : Machine 3) (seeds : List Word) :=
  (A.runWith (OracleComp.withSampleList [] (serve p D impl b keys))
    (encodeTuple [IBE.paramsWord p,keys.1]) (({},empty),seeds)).map (fun r => (r.1,r.2.1))
theorem experiment (b : Bool) (A : Machine 3) :
    (IBE.setup p impl).bind (fun keys => ((Probability.PMF.iid (uniformWord D.rom.outLen) A.time).map List.ofFn).bind
      (saved p D impl b keys A)) = IBEAdaptiveROM.experiment p D impl b A := by
  apply congrArg (PMF.bind (IBE.setup p impl))
  funext keys
  have law := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time (encodeTuple [IBE.paramsWord p,keys.1])).1.run_interpret_presample
    (uniformWord D.rom.outLen) [] (serve p D impl b keys) (({},empty) : S)
  unfold saved ROM.runAdversary Machine.runWith
  simpa only [ProbOracleComp.run_interpret_eq_runWith,local_law,online] using law
end Foundations.IBEClockedTape
