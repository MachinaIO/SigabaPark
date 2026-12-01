import Definitions.Def_Foundations_FDHCacheRequest
import Definitions.Def_Foundations_FDHTDFComponents

/-! # Local compiled handler for the generic TDP full-domain hash inversion game
A fresh uniform word, the table lookup, the native keyed forward evaluation,
admission and the phase transition share a single correlated computation. -/
namespace Foundations.FDHCompiledCache
open SigabaNeo Cslib ROM FDHDynamicSlot FDHRuntimePhase FDHRuntimePhaseLaw FDHCacheCapacity
open FDHCacheEvaluation FDHCacheRequest FDHNativeSigningJournal
def lens (h : ROM.Params) (p : Signature.Params) (pub : Bool) :=
  if pub then Finset.range (h.maxInput+1) else (Finset.range (h.maxInput+1)).filter (·∈p.msgLens)
theorem admitted (h : ROM.Params) (p : Signature.Params) (q : Fin 2 × Word) :
    HasLen (lens h p (FDHROM.isPublic q)) q.2 ↔
      q.2.length≤h.maxInput ∧ (FDHROM.isPublic q=true ∨ allowed p q.2=true) := by
  cases hp : FDHROM.isPublic q <;> simp [HasLen,lens,hp,allowed,Signature.IsMsg,Nat.lt_succ_iff]
  intro _;exact decide_eq_true_iff.symm
structure Args where
  h : ROM.Params
  p : Signature.Params
  tp : TDF.Params
  N : ℕ
  B : ℕ
  pub : Bool
  M : Machine
noncomputable def lookup (a : Args) := FDHRuntimeLookup.machine a.h a.N a.B
noncomputable def image (a : Args) := FDHCacheEvaluation.machine (TDF.paramsWord a.tp) (lookup a).time a.M
noncomputable def req (a : Args) : FDHCacheRequest.Args := ⟨lens a.h a.p a.pub,a.pub,(image a).time⟩
noncomputable def route (a : Args) := FDHCacheRequest.machine (req a)
noncomputable def machine (a : Args) :=
  (((lookup a).andThenLin (image a)).andThenLin (route a)).andThenLin (FDHRuntimePhase.machine (route a).time)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
private theorem point (a : Args) (q : Fin 2 × Word) (s : Store) (pk y : Word) (f : Word → Word)
    (ok : Valid a.h a.N s)
    (eval : ∀ x,x.length=a.h.outLen →
      (a.M.run (encodeTuple [TDF.paramsWord a.tp,pk,x])).map StreamCipher.dec1=PMF.pure (f x))
    (B : ℕ) (v : Word) (hv : v∈(uniformWord a.h.outLen).support)
    (cap : (row q.2 (encodeTuple [Signature.paramsWord a.p,pk]) y s v).length≤B) :
    let src := encodeTuple [Signature.paramsWord a.p,pk]
    (FDHCacheEvaluation.machine (TDF.paramsWord a.tp) B a.M).run (row q.2 src y s v)=
      PMF.pure (packet f src y q.2 s v) := by
  intro src
  let r := row q.2 src y s
  let z := packet f src y q.2 s
  have len : (rootFor q.2 s v).length=a.h.outLen := by
    cases hit : s.2.table.lookup q.2 with
    | none => simpa [rootFor,hit] using BitString.length_of_mem_support_uniformList hv
    | some x =>
      obtain ⟨l,t,eq,_⟩ := List.lookup_eq_some_iff.mp hit
      exact (by simpa [rootFor,hit] using (ok.2.2 (q.2,x) (eq ▸ List.mem_append_right _ (List.mem_cons_self ..))).2)
  rw [FDHCacheEvaluation.run _ _ _ _ _ _ _ _ _ cap]
  let x := rootFor q.2 s v
  change (a.M.run _).map ((fun w => encodeTuple [w,encodeTuple [x,r v]]) ∘ StreamCipher.dec1)=_
  rw [←PMF.map_comp,eval _ len,PMF.pure_map]
  rfl

private theorem pipe {α β : Type} (L E P F : Machine) (input : Word) (μ : PMF α) (rows pkts reqs : α → Word)
    (ν : PMF β) (view : β → Word)
    (look : L.run input=μ.map rows)
    (ev : ∀ v∈μ.support,(rows v).length≤L.time → E.run (rows v)=PMF.pure (pkts v))
    (pre : ∀ v∈μ.support,(pkts v).length≤E.time → P.run (pkts v)=PMF.pure (reqs v))
    (fin : (∀ v∈μ.support,(reqs v).length≤P.time) →
       (μ.bind fun v => F.run (reqs v))=ν.map view) :
    (((L.andThenLin E).andThenLin P).andThenLin F).run input=ν.map view := by
  have evalOne (v : α) (hv : v∈μ.support) := ev v hv (ElGamalM.length_le_time_of_mem L input (rows v) (by
    rw [look];exact (PMF.mem_support_map_iff ..).mpr ⟨v,hv,rfl⟩))
  have prepare (v : α) (hv : v∈μ.support) := pre v hv (ElGamalM.length_le_time_of_mem E (rows v) (pkts v)
    (by rw [evalOne v hv];simp))
  rw [Machine.run_andThenLin,ChapterThirteenNativeSequence.run L E P input μ rows pkts reqs look evalOne prepare,PMF.bind_map]
  exact fin (fun v hv => ElGamalM.length_le_time_of_mem P (pkts v) (reqs v) (by rw [prepare v hv];simp))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem run (a : Args) (q : Fin 2 × Word) (s : Store) (pk y : Word) (f : Word → Word)
    (ok : Valid a.h a.N s) (op : a.pub=FDHROM.isPublic q)
    (eval : ∀ x,x.length=a.h.outLen →
      (a.M.run (encodeTuple [TDF.paramsWord a.tp,pk,x])).map StreamCipher.dec1=PMF.pure (f x))
    (fit : (encodeTuple [q.2,FDHRuntimeLookup.store (encodeTuple [Signature.paramsWord a.p,pk]) y
      (tagP s.1) (dataP s.1) (ROMKDF.CacheEncoding.cache s.2)]).length≤a.B) :
    let src := encodeTuple [Signature.paramsWord a.p,pk]
    let input := encodeTuple [q.2,FDHRuntimeLookup.store src y (tagP s.1) (dataP s.1) (ROMKDF.CacheEncoding.cache s.2)]
    (machine a).run input=(FDHDynamicSlot.host a.h (allowed a.p) f y q s).map observe := by
  intro src input
  apply pipe (lookup a) (image a) (route a) (FDHRuntimePhase.machine (route a).time) input (uniformWord a.h.outLen)
    (row q.2 src y s) (packet f src y q.2 s) (request a.h (allowed a.p) f y q s)
  · exact FDHRuntimeLookup.run a.h a.N a.B q.2 src y _ _ s.2 fit ok.2.1 (entriesFit _ _ _ ok)
  · exact point a q s pk y f ok eval (lookup a).time
  · intro v _ size
    have domain := admitted a.h a.p q
    exact FDHCacheRequest.run (req a) a.h (allowed a.p) f src y q s v op (by simpa only [req,op] using domain) size
  · exact FDHRuntimePhaseLaw.run a.h (allowed a.p) f y q s ok.1 (route a).time

end Foundations.FDHCompiledCache
