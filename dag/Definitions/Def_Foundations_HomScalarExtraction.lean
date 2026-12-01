import Definitions.Def_Foundations_HomScalarMachine
import Definitions.Def_Foundations_HomSigmaExtract
/-! # Native extraction without a scalar oracle
The verifier's two accepting equations imply that the response quotient raised
to the computed inverse gives a preimage. Only encoded group division and
group action are required by the extraction machine. -/
namespace Foundations.HomScalarExtraction
open SigabaNeo Cslib SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo HomSigmaTape RSAHashWires RSAHashStages ShamirRoot SigmaShares
variable {G H : Type} [CommGroup G] [CommGroup H] (D : Encoding G H)
structure Ops where
  group : ℕ
  target : ℕ
  challenge : ℕ
  identity : W
  sample : Machine
  hom : Machine
  actG : Machine
  actH : Machine
  divide : Machine
  member : Machine
noncomputable def scalarStage (h m : ℕ) := if m=1 then seq (HomScalarMachine.sort h)
  (route [1,h,h] (tuple [.reg 0,.literal (toBits (h+m.size) 0)])) else HomScalarMachine.program h m
noncomputable def kit (O : Ops) (m : ℕ) : Kit :=
  ⟨O.group,O.target,O.challenge,O.challenge+m.size,O.identity,O.sample,O.hom,O.actG,O.actH,O.divide,
    (scalarStage O.challenge m).M,O.member⟩
structure GroupLaws (O : Ops) (m : ℕ) : Prop where
  srcLen : ∀ a,(D.src a).length=O.group
  dstLen : ∀ a,(D.dst a).length=O.target
  one : O.identity=D.src 1
  divide : ∀ a b,O.divide.run (encodeTuple [D.src a,D.src b])=PMF.pure (D.src (a/b))
  act : ∀ a b (neg : Bool) (bits : W),bits.length=O.challenge+m.size →
    O.actG.run (encodeTuple [D.src a,D.src b,[neg],bits])=
      PMF.pure (D.src (a*(if neg then (b^(value bits))⁻¹ else b^(value bits))))
noncomputable def answer (a b : G) (c d : W) (bits : W) :=
  if value c<value d then ((a/b)^(value bits))⁻¹ else (a/b)^(value bits)
theorem machine (O : Ops) (m : ℕ) (L : GroupLaws D O m) (pw t c d : W) (y : H) (a b : G)
    (ht : t.length=O.target) (hc : c.length=O.challenge) (hd : d.length=O.challenge)
    (bits : W) (lb : bits.length=O.challenge+m.size)
    (scalar : (kit O m).scalar.run (encodeTuple [c,d])=PMF.pure (encodeTuple [[decide (value c<value d)],bits])) :
    (extract (kit O m) pw.length).M.run (encodeTuple [pw,D.dst y,t,c,D.src a,d,D.src b])=
      PMF.pure (encodeTuple [D.src (answer a b c d bits)]) := by
  let K := kit O m
  let ws := [pw,D.dst y,t,c,D.src a,d,D.src b]
  let sign := decide (value c<value d)
  let raw := encodeTuple [[sign],bits]
  let regs := raw::D.src (a/b)::ws
  have frame : raw.length=limbs2 1 K.magnitude :=
    (SigmaORView.len_report ([sign],bits)).trans (by simp [lb,K,kit])
  have rawlen : raw.length=limbs2 1 (O.challenge+m.size) := frame
  have ft := firstField_eval regs 0 [sign] bits rfl
  have fz := secondField_eval regs 0 [sign] bits rfl
  change eval id (encodeTuple regs) regs (firstField 0 1)=[sign] at ft
  rw [lb] at fz
  change eval id (encodeTuple regs) regs (secondField 0 1 (O.challenge+m.size))=bits at fz
  have arg : eval id (encodeTuple regs) regs (extArg K)=encodeTuple [D.src 1,D.src (a/b),[sign],bits] := by
    simp only [extArg,eval_tuple,List.map_cons,List.map_nil,eval,List.map_id,ft]
    change encodeTuple [O.identity,D.src (a/b),[sign],eval id (encodeTuple regs) regs (secondField 0 1 (O.challenge+m.size))]=_
    rw [L.one,fz]
  rw [extract,bind_law _ _ _ _ ws (by simp [ws,sizes,kit,L.srcLen,L.dstLen,ht,hc,hd])]
  change (O.divide.run (encodeTuple [D.src a,D.src b])).bind _=_
  rw [L.divide,PMF.pure_bind,bind_law _ _ _ _ _ (by simp [ws,sizes,kit,L.srcLen,L.dstLen,ht,hc,hd])]
  change ((kit O m).scalar.run (encodeTuple [c,d])).bind _=_
  rw [scalar,PMF.pure_bind]
  change (bindOp _ _ _ _).M.run (encodeTuple regs)=_
  rw [bind_law _ _ _ _ regs (by simp [regs,ws,sizes,K,kit,rawlen,L.srcLen,L.dstLen,ht,hc,hd]),arg]
  change (O.actG.run (encodeTuple [D.src 1,D.src (a/b),[sign],bits])).bind _=_
  rw [L.act _ _ sign bits lb,PMF.pure_bind]
  have out : 1*(if sign then ((a/b)^(value bits))⁻¹ else (a/b)^(value bits))=answer a b c d bits := by simp [sign,answer]
  rw [out]
  simpa [eval,output1] using route_run _ output1 (D.src (answer a b c d bits)::regs)
    (by simp [regs,ws,sizes,K,kit,rawlen,L.srcLen,L.dstLen,ht,hc,hd])
theorem valid (f : G →* H) (y t : H) (a b : G) (c d : W) (bits : W)
    (hc : PreimageSigma.Accept f y t (value c) a) (hd : PreimageSigma.Accept f y t (value d) b)
    (inv : value bits*(max (value c) (value d)-min (value c) (value d))%Nat.card H=1) :
    f (answer a b c d bits)=y := by
  unfold answer
  split
  next h =>
    rw [max_eq_right h.le,min_eq_left h.le,Nat.mul_comm] at inv
    rw [←inv_pow,inv_div,map_pow,PreimageSigma.ratio f hd hc h.le,←pow_mul,←pow_mod_natCard,inv,pow_one]
  next h =>
    have le := le_of_not_gt h
    rw [max_eq_left le,min_eq_right le,Nat.mul_comm] at inv
    rw [map_pow,PreimageSigma.ratio f hc hd le,←pow_mul,←pow_mod_natCard,inv,pow_one]
theorem extract_root [Fintype G] [Fintype H] (f : G →* H) (O : Ops) (L : GroupLaws D O (Nat.card H))
    (pw t c d : W) (y u : H) (a b : G) (ht : t.length=O.target)
    (hc : c.length=O.challenge) (hd : d.length=O.challenge) (ne : c≠d)
    (least : 2^O.challenge≤(Nat.card G*Nat.card H).minFac)
    (ac : PreimageSigma.Accept f y u (value c) a) (ad : PreimageSigma.Accept f y u (value d) b) :
    ∃ x : G,f x=y ∧ (extract (kit O (Nat.card H)) pw.length).M.run
      (encodeTuple [pw,D.dst y,t,c,D.src a,d,D.src b])=PMF.pure (encodeTuple [D.src x]) := by
  let m := Nat.card H
  have wc : c=toBits O.challenge (value c) := RSATDF.InvModP.word_eq hc rfl
  have wd : d=toBits O.challenge (value d) := RSATDF.InvModP.word_eq hd rfl
  have cn : value c<2^O.challenge := hc ▸ val_lt c
  have dn : value d<2^O.challenge := hd ▸ val_lt d
  have apart : value c≠value d := fun eq => ne (wc.trans ((congrArg (toBits O.challenge) eq).trans wd.symm))
  have pos : 0<O.challenge := by by_contra! h;have z : O.challenge=0 := by omega
                                 rw [z] at cn dn;simp only [pow_zero] at cn dn;omega
  by_cases trivial : m=1
  · let bits := toBits (O.challenge+m.size) 0
    have sorted := HomScalarMachine.sorted O.challenge (value c) (value d) pos cn dn
    rw [←wc,←wd] at sorted
    have raw' : (kit O m).scalar.run (encodeTuple [c,d])=PMF.pure (encodeTuple [[decide (value c<value d)],bits]) := by
      change (scalarStage O.challenge m).M.run _=_
      rw [scalarStage,if_pos trivial,followed _ _ _ _ sorted,route_run _ _ _ (by simp)]
      simp [eval_tuple,eval,bits]
    letI : Subsingleton H := (Nat.card_eq_one_iff_unique.mp trivial).1
    exact ⟨_,Subsingleton.elim _ _,machine D O m L pw t c d y a b ht hc hd bits (by simp [bits]) raw'⟩
  · have mp : 1<m := by have : 0<m := Nat.card_pos;omega
    let diff := max (value c) (value d)-min (value c) (value d)
    have g := Nat.coprime_of_lt_minFac (n:=Nat.card G*Nat.card H) (m:=diff)
      (by unfold diff;omega) (by unfold diff;omega)
    have cop : diff.Coprime m := (Nat.coprime_mul_iff_left.mp g).2.symm
    obtain ⟨lb,iv,raw⟩ := HomScalarMachine.law O.challenge m _ _ pos mp cn dn apart cop
    let bits := BezoutInverseMachine.coefficient (O.challenge+m.size) diff m
    have raw' : (kit O m).scalar.run (encodeTuple [c,d])=PMF.pure (encodeTuple [[decide (value c<value d)],bits]) := by
      change (scalarStage _ _).M.run _=_
      rw [scalarStage,if_neg trivial]
      rw [←wc,←wd] at raw
      exact raw
    exact ⟨_,valid f y u a b c d bits ac ad iv,machine D O m L pw t c d y a b ht hc hd bits lb raw'⟩
end Foundations.HomScalarExtraction
