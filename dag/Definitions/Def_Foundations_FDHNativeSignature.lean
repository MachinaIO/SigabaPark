import Definitions.Def_Foundations_FDHTDFSigningCall
import Definitions.Def_Foundations_FDHCacheEvaluation

/-! # FDH signing with the trapdoor read from the native signature input
The one-channel tape parses the generated secret key and message, sends only
the message to the shared ROM, and invokes the native TDP inversion machine
on the resulting digest under that runtime key. -/
namespace Foundations.FDHNativeSignature
open SigabaNeo Cslib ROM IDHostCircuit FDHRuntimeWires FDHSingleCall
noncomputable def pick := tupleW [field 2,field 1]
noncomputable def invertInput :=
  let x := IDHostCircuit.root FDHRuntimeInit.input
  tupleW [FDHRuntimeInit.paramsWire,x.atField 1,x.atField 0]
noncomputable def post (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (T w : ℕ) :=
  let a : FDHRuntimeInit.Args := ⟨TDF.paramsWord tp,0,2*(T+w)+2⟩
  (invertInput.gate a).M.andThenLin (t.machine TDF.Alg.invert)
noncomputable def signer (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (T w : ℕ) :=
  let M := post tp t T w
  FDHSingleCall.machine T w T (List.range (T+1)) (pick.gate (horizon T w T M)).M M

private theorem getLen : ∀ x : Word,(Turing.MultiTapeTM.unframe x).length≤x.length
  | true::_::x => by have := getLen x;simp only [Turing.MultiTapeTM.unframe,List.length_cons];omega
  | [] | [true] | false::_ => by simp [Turing.MultiTapeTM.unframe]
private theorem pickLaw (B : ℕ) (x : Word) (hx : x.length≤B) :
    (pick.gate B).M.run x=PMF.pure (encodeTuple [nth 2 x,nth 1 x]) := by
  let d : FDHRuntimeWires.input.D B := ⟨x,hx⟩
  apply (pick.run B d).trans
  simp [pick,tuple_value,field,value_at,raw,IDHostCircuit.root,FDHRuntimeWires.input,d]
theorem postRun (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (T w : ℕ) (sk y : Word)
    (hk : sk.length≤T) (hy : y.length≤w) :
    (post tp t T w).run (encodeTuple [y,sk])=(t.machine TDF.Alg.invert).run (encodeTuple [TDF.paramsWord tp,sk,y]) := by
  let a : FDHRuntimeInit.Args := ⟨TDF.paramsWord tp,0,2*(T+w)+2⟩
  let d : FDHRuntimeInit.input.D a := ⟨_,show (encodeTuple [y,sk]).length≤2*(T+w)+2 by simp [PRFMAC.length_two];omega⟩
  have law : invertInput.value a d=encodeTuple [TDF.paramsWord tp,sk,y] := by
    simp [invertInput,tuple_value,value_at,IDHostCircuit.root,FDHRuntimeInit.paramsWire,FDHRuntimeInit.constant,
      FDHRuntimeInit.input,nth_tuple,List.getD,a,d]
  change ((invertInput.gate a).M.andThenLin _).run (FDHRuntimeInit.input.word a d)=_
  rw [Machine.run_andThenLin,invertInput.run,law,PMF.pure_bind]
theorem signRun (h : ROM.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (T : ℕ)
    (sp sk m : Word) (s : State) (ad : m.length≤h.maxInput) (good : ROMHashImpl.Sized h s)
    (fit : (encodeTuple [sp,sk,m]).length≤T) :
    (signer tp t T h.outLen).runWith (fun q => ROM.hash h false q.2) (encodeTuple [sp,sk,m]) s =
      (ROM.hash h false m s).bind (fun r =>
        ((t.machine TDF.Alg.invert).run (encodeTuple [TDF.paramsWord tp,sk,r.1])).map (fun w => (w,r.2))) := by
  let draw := fun x : Word => PMF.pure (nth 2 x,nth 1 x)
  have tags (x : Word) (hx : x.length∈List.range (T+1)) (r : Word × Word) (hr : r∈(draw x).support) : r.2.length≤T := by
    rw [PMF.mem_support_pure_iff] at hr
    subst r
    exact ((getLen _).trans (HashSignS.length_dropFrame_le x)).trans (Nat.le_of_lt_succ (List.mem_range.mp hx))
  rw [signer,FDHSingleCall.law _ _ _ _ _ _ draw
    (by intro q hq;simpa [draw] using pickLaw _ q hq) tags _ _ _ fit (List.mem_range.mpr (Nat.lt_succ_of_le fit))]
  have decoded : draw (encodeTuple [sp,sk,m])=PMF.pure (m,sk) := by simp [draw,nth_tuple,List.getD]
  rw [decoded,PMF.pure_bind]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  have hy := (ROMHashImpl.reply_size h false m s ad good r hr).1
  have hk := (Cascade.PacketRoute.field_len [sp,sk,m] sk (by simp)).trans fit
  dsimp only
  rw [List.take_of_length_le hy.le,postRun _ _ _ _ sk r.1 hk hy.le]
end Foundations.FDHNativeSignature
