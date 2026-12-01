import Definitions.Def_Foundations_BonehFranklinIndexedCacheTape
import Definitions.Def_Foundations_BLSBoundedReduction

/-! The stopped simulator's indexed ROM lookup, including bounded private
randomness, on runtime identity and table words. Its output encodes the
returned entry and updated table. The comparison covers hits and stops. -/
namespace Foundations.BonehFranklin.SampledCache
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib IndexedSimulator ShamirRoot Cascade.PacketRoute Yao.PrepWriter IndexedCacheTape
open scoped ENNReal
def before (L : ℕ) (hdr : Word) := tuple [lit hdr,field L 1,field L 2]
def afterDraw (L : ℕ) := tuple [field L 2,field L 3,field L 1]
noncomputable def stage (P : CP) (E N idx B t : ℕ) :=
  let w := P.val.q.log2+1
  let hdr := BLSBoundedSampler.input w P.val.q
  let L := 30*(B+hdr.length+1)
  seq (route L [1,2] (before L hdr)) (seq (first L (BLSVerifyMachine.evaluator (BLSBoundedSampler.machine w t)))
    (seq (route L [1,2,3] (afterDraw L)) (IndexedCacheTape.stage E N idx B)))
def out (P : CP) (idx : ℕ) (q : Word) (s : Cache P) (v : Fin P.val.q) :=
  let x := update P idx q s v
  answer P x.1 x.2

attribute [local irreducible] IndexedCacheTape.stage BLSBoundedSampler.machine
set_option maxRecDepth 3500 in
theorem run (P : CP) (E N idx B t : ℕ) (q : Word) (s : Cache P)
    (hn : s.length≤N) (hold : ∀ e∈repr P s,GGMHM.EntOK E e) (fresh : ∀ r,GGMHM.EntOK E (q,entry P r))
    (room : q.length+(wire P s).length+(2*(P.val.q.log2+1)+1)≤B) :
    (stage P E N idx B t).M.run (encodeTuple [q,wire P s]) =
      (BLSBoundedSampler.boundedFin P.val.q t).map (out P idx q s) := by
  let w := P.val.q.log2+1
  let hdr := BLSBoundedSampler.input w P.val.q
  let L := 30*(B+hdr.length+1)
  let tab := wire P s
  have budget : q.length+tab.length+(2*w+1)≤B := room
  have dq : q.length≤L := by dsimp [L];omega
  have dt : tab.length≤L := by dsimp [L];omega
  have a : (route L [1,2] (before L hdr)).M.run (encodeTuple [q,tab])=PMF.pure (encodeTuple [hdr,q,tab]) := by
    rw [route_run _ _ [q,tab] _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl (by simp [GGM.length_encodeTuple',L] at * <;> omega)]
    simp (config:={decide:=true}) [before,value_tuple,lit,field,slice,env,port,GlueP.ld,GlueP.updApp,
      Function.update_apply,List.take_of_length_le dq,List.take_of_length_le dt]
  let R := BLSVerifyMachine.evaluator (BLSBoundedSampler.machine w t)
  have rand : R.M.run hdr=(BLSBoundedSampler.boundedFin P.val.q t).map (fun v => BLSBoundedSampler.word w v.val) :=
    BLSBoundedSampler.machine_fin P.val.q t
  have carried := first_run L R hdr [q,tab] (by simp [GGM.length_encodeTuple',L] at * <;> omega)
  rw [rand,PMF.map_comp] at carried
  rw [stage,followed _ _ _ _ a,ShamirRoot.seq,Machine.run_andThenLin,carried,PMF.bind_map,PMF.map]
  apply RSATDF.MachAssembly.bind_congr_support
  intro v _
  let z := BLSBoundedSampler.word w v.val
  have zl : z.length=2*w+1 := by simp [z,BLSBoundedSampler.word,encodeTuple_cons,encodeTuple_nil]
  have dz : z.length≤L := by dsimp [L];omega
  have next : (route L [1,2,3] (afterDraw L)).M.run (encodeTuple [z,q,tab])=PMF.pure (encodeTuple [q,tab,z]) := by
    rw [route_run _ _ [z,q,tab] _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl (by simp [GGM.length_encodeTuple',L] at * <;> omega)]
    simp (config:={decide:=true}) [afterDraw,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
      Function.update_apply,List.take_of_length_le dq,List.take_of_length_le dt,List.take_of_length_le dz]
  exact (followed _ (IndexedCacheTape.stage E N idx B) _ _ next).trans
    (IndexedCacheTape.run P E N idx B q s v hn hold fresh (by change q.length+tab.length+z.length≤B;omega))

private theorem constant {α β : Type} (D : PMF α) (v : β) : D.map (fun _ => v)=PMF.pure v := PMF.map_const ..

theorem ideal (P : CP) (idx : ℕ) (q : Word) (s : State P) :
    (get P idx q s).map (fun z => answer P z.1 z.2.cache) =
      (BLSGroupROM.uniformScalar P).map (out P idx q s.cache) := by
  rw [show out P idx q s.cache = fun v => answer P (update P idx q s.cache v).1 (update P idx q s.cache v).2 from rfl]
  cases h : s.cache.lookup q with
  | some r => simp [IndexedSimulator.get,update,out,h,constant]
  | none =>
    by_cases mark : s.cache.length=idx <;> simp [IndexedSimulator.get,out,update,h,mark,PMF.map_comp,Function.comp_def,constant]

theorem mass (P : CP) (E N idx B t : ℕ) (q : Word) (s : State P)
    (hn : s.cache.length≤N) (hold : ∀ e∈repr P s.cache,GGMHM.EntOK E e) (fresh : ∀ r,GGMHM.EntOK E (q,entry P r))
    (room : q.length+(wire P s.cache).length+(2*(P.val.q.log2+1)+1)≤B) :
    BLSOnlineLoss.Dominates (BLSBoundedReduction.keep t) ((get P idx q s).map (fun z => answer P z.1 z.2.cache))
      ((stage P E N idx B t).M.run (encodeTuple [q,wire P s.cache])) := by
  rw [run P E N idx B t q s.cache hn hold fresh room,ideal]
  exact BLSOnlineLoss.map (BLSBoundedReduction.fin _ t) _
end Foundations.BonehFranklin.SampledCache
