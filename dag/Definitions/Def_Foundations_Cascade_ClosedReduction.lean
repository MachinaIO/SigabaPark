import Definitions.Def_Foundations_Cascade_ResumeLaw
import Definitions.Def_Foundations_Cascade_ResumeCost

/-! # The closed stateful cascade hybrid reduction

The adversary is run by a forwarding machine whose private tape holds the
two hybrid indices, its prefix-free history and its lazily sampled nodes.
The fixed polynomial bound covers the adversary, PRF, packet program and
both forwarding passes.
-/
namespace Foundations.Cascade.ClosedReduction
open SigabaNeo Cslib LazyChildren NMAC PrivateState PublicPacketCost ReachablePacket

noncomputable def machine (x : Args) := ForwardCost.reduction (ResumeCost.args x)

theorem law (x : Args) (F : Word → Word → Word)
    (hc : Computes (prfP x.s x.k x.n) x.f F) (hw : PRF.WellFormed (prfP x.s x.k x.n) x.f) :
    ReductionLaw (prfP x.s x.k x.n) x.ell x.s' F x.t1 (bits x) x.A (machine x) := by
  apply ForwardReduction.reductionLaw x.s x.k x.n x.ell x.s' x.t1 x.f F hc hw x.A
    (PacketMachine.stage x).M (E x) (ContextTape.persistent (T x)) (Inv (params x) (T x) (I x))
    (PacketKernels.prep x.ell x.t1 (bits x) x.n (T x))
    (PacketKernels.resume x.s x.k x.n x.ell x.s' (T x) x.f) trivial rfl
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

theorem uniform :
    ∃ c e : ℕ, ∀ (k n ell s s' t1 : ℕ) (f : Impl PRF.sig) (F : Word → Word → Word),
      Computes (prfP s k n) f F → PRF.WellFormed (prfP s k n) f →
      ∀ A : Machine 1, ∃ B : Machine 1,
        ReductionLaw (prfP s k n) ell s' F t1 (Nat.log 2 A.time+1) A B ∧
          B.cost≤c*((s+s'+k+n+ell+t1+1)*PRF.cost f*A.cost)^e := by
  obtain ⟨C,D,h⟩ := ResumeCost.reduced
  refine ⟨C,D,?_⟩
  intro k n ell s s' t1 f F hc hw A
  let x : Args := ⟨s,s',k,n,ell,t1,f,A⟩
  exact ⟨machine x,law x F hc hw,h x⟩

end Foundations.Cascade.ClosedReduction
