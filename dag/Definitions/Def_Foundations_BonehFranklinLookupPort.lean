import Definitions.Def_Foundations_BonehFranklinCacheResponse

/-! Both stopped-simulator lookup ports use one randomized tape. The query,
table, source point and marked answer are runtime fields. A hit, a fresh
ordinary index, and a fresh reserved index all return the encoding of the
native answer, marker, and updated table. -/
namespace Foundations.BonehFranklin.LookupPort
open SigabaNeo Cslib IndexedSimulator ShamirRoot Cascade.PacketRoute Yao.PrepWriter IndexedCacheTape
open scoped ENNReal
def prepare (L : ℕ) := tuple [tuple [field L 1,field L 2],field L 3,field L 4]
noncomputable def stage (P : CP) (E N idx B t : ℕ) :=
  let L := CacheResponse.room P B
  seq (route L [1,2,3,4] (prepare L)) (seq (first L (SampledCache.stage P E N idx B t)) (CacheResponse.stage P L))
def encoded (P : CP) (q : Word) (s : Cache P) (base marked : Word) :=
  encodeTuple [q,wire P s,base,marked]
def output (P : CP) (idx : ℕ) (q : Word) (s : Cache P) (a : ℕ) (marked : Word) (v : Fin P.val.q) :=
  let z := update P idx q s v
  CacheResponse.packet P a marked z.1 z.2

private theorem pipe {α : Type} (x : Word) (U V : Stage) (D : PMF α) (f g : α → Word)
    (h : U.M.run x=D.map f) (k : ∀ v,V.M.run (f v)=PMF.pure (g v)) : (seq U V).M.run x=D.map g := by
  rw [seq,Machine.run_andThenLin,h,PMF.bind_map,PMF.map]
  exact RSATDF.MachAssembly.bind_congr_support _ _ _ (fun v _ => k v)
attribute [local irreducible] SampledCache.stage CacheResponse.stage first route seq
theorem run (P : CP) (E N idx B t a : ℕ) (q marked : Word) (s : Cache P)
    (hn : s.length≤N) (hold : ∀ e∈repr P s,GGMHM.EntOK E e) (fresh : ∀ r,GGMHM.EntOK E (q,entry P r))
    (cap : q.length+(wire P s).length+(2*(P.val.q.log2+1)+1)≤B) (mk : marked.length≤B)
    (next : ∀ r, (wire P ((q,r)::s)).length≤B) :
    (stage P E N idx B t).M.run (encoded P q s (P.val.g1 a) marked)=
      (BLSBoundedSampler.boundedFin P.val.q t).map (output P idx q s a marked) := by
  let L := CacheResponse.room P B
  let tab := wire P s
  let base := P.val.g1 a
  have bl : base.length=2*P.val.curve.width+1 := CurvePoint.point_len ..
  have width : q.length+tab.length+(2*(P.val.q.log2+1)+1)≤B := cap
  have dq : q.length≤L := by dsimp [L,CacheResponse.room];omega
  have dt : tab.length≤L := by dsimp [L,CacheResponse.room];omega
  have dm : marked.length≤L := by dsimp [L,CacheResponse.room];omega
  have db : base.length≤L := by dsimp [L,CacheResponse.room];omega
  have pre := route_run L [1,2,3,4] [q,tab,base,marked] (prepare L) (by unfold GlueP.Reserved;decide)
    (by decide) (by decide) rfl (by simp [GGM.length_encodeTuple',L,CacheResponse.room] <;> omega)
  have one : (route L [1,2,3,4] (prepare L)).M.run (encoded P q s base marked)=
      PMF.pure (encodeTuple [encodeTuple [q,tab],base,marked]) := by
    rw [encoded,pre]
    simp (config:={decide:=true}) [prepare,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
      List.take_of_length_le dq,List.take_of_length_le dt,List.take_of_length_le db,List.take_of_length_le dm]
  have two := first_run L (SampledCache.stage P E N idx B t) (encodeTuple [q,tab]) [base,marked]
    (by simp [GGM.length_encodeTuple',L,CacheResponse.room] <;> omega)
  rw [SampledCache.run P E N idx B t q s hn hold fresh cap,PMF.map_comp] at two
  rw [stage,followed _ _ _ _ one]
  apply pipe _ (first L (SampledCache.stage P E N idx B t)) (CacheResponse.stage P L)
    (BLSBoundedSampler.boundedFin P.val.q t) _ (output P idx q s a marked) two
  intro v
  have fit : (wire P (update P idx q s v).2).length≤B := by
    cases h : s.lookup q with
    | some r => simp only [update,h];change tab.length≤B;omega
    | none => simp only [update,h];exact next _
  exact CacheResponse.run P B a marked _ _ fit mk

theorem native (P : CP) (E N idx B t a : ℕ) (q marked : Word) (s : State P)
    (hn : s.cache.length≤N) (hold : ∀ e∈repr P s.cache,GGMHM.EntOK E e) (fresh : ∀ r,GGMHM.EntOK E (q,entry P r))
    (cap : q.length+(wire P s.cache).length+(2*(P.val.q.log2+1)+1)≤B) (mk : marked.length≤B)
    (next : ∀ r, (wire P ((q,r)::s.cache)).length≤B) :
    BLSOnlineLoss.Dominates (BLSBoundedReduction.keep t)
      ((IndexedSimulator.get P idx q s).map fun z => CacheResponse.packet P a marked z.1 z.2.cache)
      ((stage P E N idx B t).M.run (encoded P q s.cache (P.val.g1 a) marked)) := by
  have h := BLSOnlineLoss.map (BoundedPorts.local_draw P idx t q s)
    (fun z => CacheResponse.packet P a marked z.1 z.2.cache)
  rw [run P E N idx B t a q marked s.cache hn hold fresh cap mk next]
  rw [show output P idx q s.cache a marked = fun v => CacheResponse.packet P a marked (update P idx q s.cache v).1 (update P idx q s.cache v).2 from rfl]
  simpa only [BoundedPorts.draw,PMF.map_comp,Function.comp_def,output] using h
end Foundations.BonehFranklin.LookupPort
