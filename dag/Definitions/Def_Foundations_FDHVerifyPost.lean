import Definitions.Def_Foundations_FDHCacheRequest
import Definitions.Def_Foundations_FDHVerificationCall
/-! # Native FDH verifier after a shared ROM response
The equality test consumes the digest and the actual public TDP output. A
signature of the wrong width or an oversized original request is rejected. -/
namespace Foundations.FDHVerifyPost
open SigabaNeo Cslib ROM IDHostCircuit FDHRuntimeInit MerkleBounds
noncomputable def arrange :=
  let x := IDHostCircuit.root FDHRuntimeInit.input
  let v := x.atField 1
  tupleW [tupleW [paramsWire,v.atField 1,v.atField 3],x]
structure Args where
  T : ℕ
  w : ℕ
  B : ℕ
def width (a : Args) := a.T+a.w+a.B
def input : Input Args width where
  D := fun a => {s : Word // s.length≤a.B}
  word := fun _ s => s.val
  cap := Args.B
  fits := fun _ s => s.property
  poly := linear (by intro a;dsimp [width];omega)
private def lens (a : Args) (full : Bool) := if full then Finset.range (a.T+1) else {a.w}
private theorem lensSize (a : Args) (full : Bool) :
    let ns := BonehBoyen.DomainPorts.list (lens a full)
    ns.length≤width a+1 ∧ ns.sum≤(width a+1)^2 := by
  intro ns
  have bound : ∀ i∈ns,i≤width a := by
    intro i hi
    cases full <;> simp [ns,lens,BonehBoyen.DomainPorts.list] at hi <;> dsimp [width] <;> omega
  have len : ns.length≤width a+1 := by
    cases full <;> simp [ns,lens,BonehBoyen.DomainPorts.list,width] <;> omega
  have sum (xs : List ℕ) (le : ∀ i∈xs,i≤width a) : xs.sum≤xs.length*(width a+1) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := le x (by simp)
      have tail := ih (fun i hi => le i (by simp [hi]))
      simp only [List.sum_cons,List.length_cons,Nat.succ_mul];omega
  exact ⟨len,(sum ns bound).trans (by simpa [pow_two] using Nat.mul_le_mul_right (width a+1) len)⟩
noncomputable def test (full : Bool) (u : Wire input) : Wire input :=
  u.feed (fun a => ⟨BonehBoyen.DomainPorts.test (lens a full),_,BonehBoyen.DomainPorts.cost _⟩)
    (fun a d => FDHRuntimePhase.bit (decide (HasLen (lens a full) (u.value a d))))
    (by intro a d;exact BonehBoyen.DomainPorts.law ..) (by
      have w : Poly width width := linear (by intro a;omega)
      have n := (w.add (const 1)).of_le (fun a => (lensSize a full).1)
      have s := ((w.add (const 1)).pow 2).of_le (fun a => (lensSize a full).2)
      repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow)
noncomputable def finish :=
  let x := IDHostCircuit.root input
  let msg := (x.atField 1).atField 1
  let ok := literal input [true]
  let bad := literal input [false]
  let eq := IDMarkedDispatch.choose (x.atField 0) ((x.atField 1).atField 0) ok bad
  tupleW [IDMarkedDispatch.choose (test true msg) ok (IDMarkedDispatch.choose (test false (msg.atField 3)) ok eq bad) bad]
noncomputable def stage (tp : TDF.Params) (w T : ℕ) := arrange.gate ⟨TDF.paramsWord tp,0,2*(T+1+w)+2⟩
noncomputable def headM (tp : TDF.Params) (M : Machine) (w T : ℕ) :=
  let a := stage tp w T
  a.M.andThenLin (Carry.onFirst (HashAuthMachine.decoded M) a.bound)
noncomputable def machine (tp : TDF.Params) (M : Machine) (w T : ℕ) :=
  let m := headM tp M w T
  m.andThenLin (finish.gate ⟨T,w,m.time⟩).M
def answer (T w : ℕ) (v dig img : Word) := encodeTuple [encBit
  (decide (v.length≤T ∧ (nth 3 v).length=w ∧ img=dig))]
private theorem finishLaw (T w B : ℕ) (v dig z : Word)
    (cap : (encodeTuple [StreamCipher.dec1 z,encodeTuple [dig,v]]).length≤B) :
    (finish.gate ⟨T,w,B⟩).M.run (encodeTuple [StreamCipher.dec1 z,encodeTuple [dig,v]])=
      PMF.pure (answer T w v dig (StreamCipher.dec1 z)) := by
  let b : Args := ⟨T,w,B⟩
  let inw := encodeTuple [dig,v]
  let e : input.D b := ⟨_,cap⟩
  apply (finish.run b e).trans
  change PMF.pure (finish.value b e)=_
  have sel (u v y n : Wire input) : (IDMarkedDispatch.choose u v y n).value b e=(if u.value b e=v.value b e then y.value b e else n.value b e) := rfl
  have dom (f : Bool) (u : Wire input) : (test f u).value b e=FDHRuntimePhase.bit (decide (HasLen (lens b f) (u.value b e))) := rfl
  simp only [finish,tuple_value,List.map_cons,List.map_nil,sel,dom,value_at]
  by_cases fits : v.length≤T <;> by_cases len : (nth 3 v).length=w <;> by_cases eq : StreamCipher.dec1 z=dig <;>
    simp [IDHostCircuit.root,input,e,b,inw,nth_tuple,List.getD,literal,lens,HasLen,FDHRuntimePhase.bit,answer,encBit,eq,fits,len]

private theorem carryLaw (N H : Machine) (B : ℕ) (x a : Word)
    (prep : H.run x=PMF.pure (encodeTuple [a,x])) (fits : (encodeTuple [a,x]).length≤B) :
    (H.andThenLin (Carry.onFirst (HashAuthMachine.decoded N) B)).run x =
      (N.run a).map (fun z => encodeTuple [StreamCipher.dec1 z,x]) := by
  rw [Machine.run_andThenLin,prep,PMF.pure_bind,SigabaNeo.Tape.Prog.encodeTuple_cons,
    Carry.run_onFirst _ B a (encodeTuple [x]) (by simpa only [SigabaNeo.Tape.Prog.encodeTuple_cons] using fits),
    HashAuthMachine.run_decoded,PMF.map_comp];rfl

private theorem headLaw (tp : TDF.Params) (M : Machine) (w T : ℕ) (v dig : Word) (hv : v.length≤T+1) (hy : dig.length≤w) :
    (headM tp M w T).run (encodeTuple [dig,v])=
      (M.run (encodeTuple [TDF.paramsWord tp,nth 1 v,nth 3 v])).map (fun z => encodeTuple [StreamCipher.dec1 z,encodeTuple [dig,v]]) := by
  let inw := encodeTuple [dig,v]
  let a : FDHRuntimeInit.Args := ⟨TDF.paramsWord tp,0,2*(T+1+w)+2⟩
  let d : FDHRuntimeInit.input.D a := ⟨inw,by simp [inw,PRFMAC.length_two,a];omega⟩
  let arg := encodeTuple [TDF.paramsWord tp,nth 1 v,nth 3 v]
  have val : arrange.value a d=encodeTuple [arg,inw] := by
    simp [arrange,tuple_value,value_at,IDHostCircuit.root,FDHRuntimeInit.input,paramsWire,constant,a,d,inw,nth_tuple,List.getD,arg]
  have bound := arrange.fits a d
  rw [val] at bound
  apply carryLaw M (arrange.gate a).M (arrange.gate a).bound inw arg _ bound
  exact (arrange.run a d).trans (congrArg PMF.pure val)

private theorem chain (H N P : Machine) (x arg : Word) (pack f : Word → Word)
    (head : H.run x=(N.run arg).map pack)
    (post : ∀ z,(pack z).length≤H.time → P.run (pack z)=PMF.pure (f z)) :
    (H.andThenLin P).run x=(N.run arg).map f := by
  rw [Machine.run_andThenLin,head,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  apply post
  apply ElGamalM.length_le_time_of_mem H x
  rw [head];exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩

theorem run (tp : TDF.Params) (M : Machine) (w T : ℕ) (v dig : Word) (hv : v.length≤T+1) (hy : dig.length≤w) :
    (machine tp M w T).run (encodeTuple [dig,v]) =
      (M.run (encodeTuple [TDF.paramsWord tp,nth 1 v,nth 3 v])).map (fun z => answer T w v dig (StreamCipher.dec1 z)) := by
  exact chain (headM tp M w T) M _ _ _ _ _ (headLaw tp M w T v dig hv hy) (fun z => finishLaw T w _ v dig z)
end Foundations.FDHVerifyPost
