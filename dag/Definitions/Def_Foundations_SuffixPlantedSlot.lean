import Definitions.Def_Foundations_SuffixFixedForward

/-! # A compiled cascade distinguisher at a designated level and position
The prefix-free tester starts with empty tables and explicit indices. No random
index choice is charged to the advantage. -/
namespace Foundations.SuffixPlantedSlot
open SigabaNeo Cslib Cascade NMAC
open Cascade.LazyChildren Cascade.PrivateState Cascade.PublicPacketCost Cascade.ReachablePacket
def initial (j i : ℕ) : Private := some ((j,i),[],[])
noncomputable def machine (x : Args) (j i : ℕ) :=
  SuffixFixedForward.fixed (ResumeCost.args x) (ContextTape.persistent (T x) (initial j i))
theorem route (x : Args) (j i : ℕ) (hj : j≤x.ell) (hi : i≤I x) (F : Word → Word → Word)
    (hc : Computes (prfP x.s x.k x.n) x.f F) (hw : PRF.WellFormed (prfP x.s x.k x.n) x.f) :
    ∀ V : Word → Word, (∀ q : Word,q.length=x.n → (V q).length=x.k) →
    ((machine x j i).runWith (PRF.evalOracle x.n fun z => PMF.pure (V z))
      (PRF.paramsWord (prfP x.s x.k x.n)) ()).map Prod.fst =
    (x.A.runWith (BoundedDispatch.oracle x.s x.k x.n x.ell x.s' x.t1 (bits x) x.A.time x.f V)
      (PrefixFreePRF.paramsWord (params x)) (initial j i)).map Prod.fst := by
  apply SuffixFixedForward.forwarding x.s x.k x.n x.ell x.s' x.t1 x.f x.A
    (PacketMachine.stage x).M (E x) (ContextTape.persistent (T x)) (Inv (params x) (T x) (I x))
    (initial j i) (PacketKernels.prep x.ell x.t1 (bits x) x.n (T x))
    (PacketKernels.resume x.s x.k x.n x.ell x.s' (T x) x.f)
    (show Inv (params x) (T x) (I x) (initial j i) from
      ⟨hj,hi,by simp [Cap.Good],by simp [CacheLookup.NodesOK],by simp [BoundedDispatch.validKeys]⟩)
    (fun _ hg => length_inv hg) (PacketMachine.prepare x)
  · intro q st _ hg z hz
    obtain ⟨c,hc,rfl⟩ := PacketKernels.support x.s x.k x.n x.ell x.s' x.t1 (bits x) (T x) q st hg z hz
    exact ⟨ChaumPedersen.Verify.payload_le ..,length_good hc⟩
  · intro q st hq hg z hz a ha
    obtain ⟨c,hc',rfl⟩ := PacketKernels.support x.s x.k x.n x.ell x.s' x.t1 (bits x) (T x) q st hg z hz
    let mid := ContextTape.code (T x) c
    have hm : mid.length≤E x := length_good hc'
    rw [PacketMachine.finish x q a mid hq ha hm]
    apply ResumeLaw.run x.s x.k x.n x.ell x.s' (T x) (I x) _ x.f F hc hw q a c hc' hq ha
    let inp := encodeTuple [q,encodeTuple [a,mid]]
    have hin : inp.length≤PacketMachine.capacity x := by
      rw [show inp=encodeTuple [q,encodeTuple [a,mid]] from rfl,PRFMAC.length_two,PRFMAC.length_two]
      unfold PacketMachine.capacity;omega
    have hout := PacketChain.pure_fits _ _ _ (PacketMachine.mode_run _ q _ [true] hin (Or.inr ⟨a,mid,[],rfl,rfl⟩))
    exact (PacketRoute.field_len [inp,inp,[true]] inp (List.mem_cons_self ..)).trans hout
  · exact fun V hV o q st _ _ => PacketKernels.step _ _ _ _ _ _ _ _ x.f V hV o q st
  · exact fun q st _ hg z hz a _ r hr => PacketKernels.preserve _ _ _ _ _ _ _ _ x.f F hc hw q st hg z hz a r hr
theorem law (x : Args) (j i : ℕ) (hj : j<x.ell) (hi : i≤I x) (F : Word → Word → Word)
    (hc : Computes (prfP x.s x.k x.n) x.f F) (hw : PRF.WellFormed (prfP x.s x.k x.n) x.f)
    (V : Word → Word) (hv : ∀ q : Word,q.length=x.n → (V q).length=x.k) :
    ((machine x j i).runWith (PRF.evalOracle x.n fun z => PMF.pure (V z))
      (PRF.paramsWord (prfP x.s x.k x.n)) ()).map Prod.fst =
      redOut (prfP x.s x.k x.n) x.ell x.s' F x.A j i V := by
  rw [route x j i hj.le hi F hc hw V hv,redOut,if_pos hj,←LazySim.output_eq]
  let p := params x
  let O := BoundedDispatch.capped x.A.time (pfW p (NodeDispatch.dispatch x.s x.k x.n x.ell j i x.f V))
  let U := BoundedDispatch.oracle x.s x.k x.n x.ell x.s' x.t1 (bits x) x.A.time x.f V
  let embed := fun st : BoundedDispatch.State => some ((j,i),st)
  have relate := ProbOracleComp.runWith_map_state O U embed (by
    intro q st
    simp only [O,U,embed,BoundedDispatch.oracle,handler,start,PMF.pure_bind,visit,PMF.map_comp,Function.comp_def]
    rfl)
    (x.A.machine.runOracle x.A.time (PrefixFreePRF.paramsWord p)) ([],[])
  have eq := congrArg (PMF.map Prod.fst) relate
  rw [PMF.map_comp] at eq
  apply eq.symm.trans
  change (x.A.runWith (BoundedDispatch.capped x.A.time (pfW p (NodeDispatch.dispatch x.s x.k x.n x.ell j i x.f V))) (PrefixFreePRF.paramsWord p) ([],[])).map Prod.fst = _
  rw [BoundedDispatch.cap_law]
  symm
  apply pfW_rep p _ _ (fun _ ts => ts) (fun st => BoundedDispatch.validKeys x.k st.2)
    (fun _ ts xs hs _ _ z hz => BoundedDispatch.preserve x.s x.k x.n j i F V xs ts hs z hz)
  · intro st ts xs hs hacc _
    rw [NodeDispatch.dispatch_eq x.s x.k x.n x.ell j i x.f F V hc hw hv xs ts hs hacc.2.1.1 hacc.2.1.2]
    exact PMF.map_id _
  · simp [BoundedDispatch.validKeys]

end Foundations.SuffixPlantedSlot
