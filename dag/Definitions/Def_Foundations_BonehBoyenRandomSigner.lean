import Definitions.Def_Foundations_BonehBoyenSignMachine
import Definitions.Def_Foundations_GQTape

/-!
# A bounded randomized Boneh–Boyen signer

The standard signature input is (parameter word, secret key, message).
The two secret scalars occupy fixed field-width slots followed by the
encoded base point. The permitted message width embeds in the scalar field.
The machine retains this input across the bounded sampler and forwards
the resulting denominator to the compiled signing arithmetic. Sampling
uses t fair bits modulo q-1 followed by one addition.
-/
namespace Foundations.BonehBoyen.RandomSigner
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashStages RSAHashWires ShamirRoot CurveField

def skWord (g : Group) (a b : ℕ) (H : Pairing.BasePoint) :=
  word g.q a ++ (word g.q b ++ g.curve.encPoint H)
def slots (g : Group) (hdr msg : ℕ) := [hdr,2*W g.q+CurvePoint.size g.curve,msg]
def denWidth (g : Group) := Sampler.width (g.q-1)
def padded (n w : ℕ) (e : Expr) : Expr := .cat e (.literal (List.replicate (w-n) false))

theorem pad (n w v : ℕ) (hn : n≤w) (hv : v<2^n) :
    toBits n v ++ List.replicate (w-n) false = toBits w v := by
  apply RSATDF.InvModP.word_eq
  · simp;omega
  · rw [RSATDF.InvModP.val_append_rep,ModArith.toBits_lt_val hv]

def parse (g : Group) (l : ℕ) := tuple
  [.take (W g.q) (.reg 2),.take (W g.q) (.drop (W g.q) (.reg 2)),
   padded l (W g.q) (.reg 3),
   padded (denWidth g) (W g.q) (.payload (denWidth g) (.reg 0)),
   .drop (2*W g.q) (.reg 2)]

noncomputable def sample (g : Group) (t : ℕ) : Stage :=
  ⟨Sampler.machine (g.q-1) t 0,_,Sampler.cost ..⟩
noncomputable def numerator (g : Group) : Stage := CurveField.Op.stage g.q .plus
def plusOne (g : Group) := (Op.plus).arg g.q (.reg 3) (.literal (word g.q 1))

noncomputable def finish (g : Group) : Stage :=
  ShamirRoot.seq (save (SignMachine.layout g) (plusOne g) (numerator g))
    (ShamirRoot.seq (route (W g.q::SignMachine.layout g) (tuple [.reg 1,.reg 2,.reg 3,.reg 0,.reg 5]))
      (SignMachine.core g))

noncomputable def stage (g : Group) (hdr l t : ℕ) : Stage :=
  let ks := slots g hdr l
  ShamirRoot.seq (save ks (.literal []) (sample g t))
    (ShamirRoot.seq (route ((2*denWidth g+1)::ks) (parse g l)) (finish g))

theorem sample_run (g : Group) (hq : 2<g.q) (t : ℕ) :
    (sample g t).M.run [] = (NumberKit.expSampler (g.q-1) t).map
      (fun j => encodeTuple [toBits (denWidth g) j]) := by
  let g' : Group := {g with curve := {g.curve with q := g.q-1}}
  exact (Sampler.run g' (by change 1<g.q-1;omega) t 0 [] (by simp)).trans (by
    simp [g',Pairing.Params.q,denWidth,Sampler.width,DLog.GroupDesc.encScalar,DLog.ECParams.desc,DHM.bitsLE_eq_toBits])

theorem finish_run (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (a b m j : Fin g.q)
    (hj : j.val+1<g.q) (H : Pairing.BasePoint) (hH : CurvePoint.reduced g.curve H) :
    (finish g).M.run (encodeTuple (SignMachine.input g a b m j H)) =
      PMF.pure (encodeTuple [SignMachine.signature g (SignMachine.nonce g a b m (j.val+1))
        (g.curve.smul (inverse g (j.val+1)) H)]) := by
  let xs := SignMachine.input g a b m j H
  have lens : xs.map List.length=SignMachine.layout g := by
    simp [xs,SignMachine.input,SignMachine.layout,fields,AdditivePad.word,CurvePoint.point_len]
  have add := AdditivePad.run_machine g.q (by omega) false 1 j.val (by omega) j.isLt
  have va : (numerator g).M.run (eval id (encodeTuple xs) xs (plusOne g)) = PMF.pure (word g.q (j.val+1)) := by
    simpa [numerator,plusOne,Op.stage,Op.arg,Op.plus,CurveField.pad,eval,xs,SignMachine.input,fields,
      AdditivePad.multiplier,Nat.mod_eq_of_lt (show 1<g.q by omega),Nat.mod_eq_of_lt hj,Nat.add_comm]
      using add
  have l' : (word g.q (j.val+1)::xs).map List.length=W g.q::SignMachine.layout g := by
    simp [lens,AdditivePad.word]
  have re := route_run _ (tuple [.reg 1,.reg 2,.reg 3,.reg 0,.reg 5]) _ l'
  rw [finish,followed _ _ _ _ (save_run _ _ _ _ _ lens va),followed _ _ _ _ re]
  exact SignMachine.core_run g hv (by omega) a b m ⟨_,hj⟩ H hH

private theorem seq_map {α : Type} (f k : Stage) (x : Word) (μ : PMF α)
    (input output : α → Word) (hf : f.M.run x = μ.map input)
    (hk : ∀ j ∈ μ.support, k.M.run (input j) = PMF.pure (output j)) :
    (ShamirRoot.seq f k).M.run x = μ.map output := by
  rw [ShamirRoot.seq,Machine.run_andThenLin,hf,PMF.bind_map,PMF.map]
  apply RSATDF.MachAssembly.bind_congr_support
  exact hk

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
theorem run (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (hdr : Word) (l t : ℕ)
    (hl : l≤g.q.log2) (a b m : Fin g.q) (hm : m.val<2^l)
    (H : Pairing.BasePoint) (hH : CurvePoint.reduced g.curve H) :
    (stage g hdr.length l t).M.run (encodeTuple [hdr,skWord g a b H,toBits l m.val]) =
      (NumberKit.expSampler (g.q-1) t).map fun j =>
        encodeTuple [SignMachine.signature g (SignMachine.nonce g a b m (j+1))
          (g.curve.smul (inverse g (j+1)) H)] := by
  let xs := [hdr,skWord g a b H,toBits l m.val]
  let ks := slots g hdr.length l
  have lens : xs.map List.length=ks := by
    simp [xs,ks,slots,skWord,W,AdditivePad.word,CurvePoint.point_len];omega
  have hs := GQTape.save_law ks (.literal []) (sample g t) xs lens
  simp only [eval,List.map_nil,sample_run g hq t,PMF.map_comp] at hs
  apply seq_map _ _ _ _ _ _ hs
  intro j hj
  have hj' := DHM.DHImpl.mem_support_expSampler (by omega : 0<g.q-1) hj
  have hsm : j<2^(denWidth g) := hj'.trans Nat.lt_log2_self
  have hqw : g.q.log2 < W g.q := by
    have h := Nat.lt_size.mpr (Nat.log2_self_le (by omega : g.q≠0))
    change g.q.log2<g.q.size+1;omega
  have hdw : denWidth g ≤ W g.q := by
    have h := Nat.size_le.mpr ((Nat.sub_le g.q 1).trans_lt (Nat.lt_size_self g.q))
    have hh := Nat.lt_size.mpr (Nat.log2_self_le (by omega : g.q-1≠0))
    change (g.q-1).log2+1≤g.q.size+1;omega
  let z := encodeTuple [toBits (denWidth g) j]
  have zlen : z.length=2*denWidth g+1 := by simp [z,encodeTuple_cons,encodeTuple_nil]
  have ly : (z::xs).map List.length= (2*denWidth g+1)::ks := by simp [zlen,lens]
  have pz : payload false (denWidth g) z = toBits (denWidth g) j := by
    simpa [z,encodeTuple_cons,encodeTuple_nil] using payload_frame (toBits (denWidth g) j) []
  have strip (v : ℕ) (tail : Word) : (word g.q v ++ tail).drop (W g.q)=tail := by
    simpa only [AdditivePad.word,length_toBits] using List.drop_append_length (l₁:=word g.q v) (l₂:=tail)
  have front (v : ℕ) (tail : Word) : (word g.q v ++ tail).take (W g.q)=word g.q v := by
    simpa only [AdditivePad.word,length_toBits] using List.take_append_length (l₁:=word g.q v) (l₂:=tail)
  have sh : (skWord g a b H).drop (2*W g.q)=g.curve.encPoint H := by
    rw [two_mul,← List.drop_drop]; exact (congrArg (List.drop (W g.q)) (strip a _)).trans (strip b _)
  have prep : eval id (encodeTuple (z::xs)) (z::xs) (parse g l) =
      encodeTuple (SignMachine.input g a b m j H) := by
    simp only [parse,eval_tuple,List.map_cons,List.map_nil,eval,xs,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some,padded,List.map_id_fun,id_eq,sh,pz]
    simp [skWord,front,strip,pad _ _ _ (hl.trans hqw.le) hm,pad _ _ _ hdw hsm,
      SignMachine.input,fields,AdditivePad.word,sh]
  have hj0 : j < g.q := by omega
  have hj1 : j+1 < g.q := by omega
  have op := finish_run g hv hq a b m ⟨j,hj0⟩ hj1 H hH
  have routed := (route_run ((2*denWidth g+1)::ks) (parse g l) (z::xs) ly).trans (congrArg PMF.pure prep)
  have whole := (followed (route ((2*denWidth g+1)::ks) (parse g l)) (finish g)
    (encodeTuple (z::xs)) (encodeTuple (SignMachine.input g a b m j H)) routed).trans op
  simp only [Function.comp_apply]
  simpa only [ks,z,Fin.val_mk] using whole

end Foundations.BonehBoyen.RandomSigner
