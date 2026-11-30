import Definitions.Def_Foundations_HomSigmaHonest
/-! # The response quotient and signed Bezout coefficient recover a group preimage -/
namespace Foundations.HomSigmaTape
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib RSAHashWires RSAHashStages ShamirRoot SigmaShares
variable {G H : Type} [CommGroup G] [CommGroup H] {D : Encoding G H} {f : G →* H}
variable {K : Kit} {μ : PMF G} (L : Laws D f K μ)
theorem power (a : G) (z : ℤ) : (if z<0 then (a^z.natAbs)⁻¹ else a^z.natAbs)=a^z := by
  cases z with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc]
theorem quotient (a b : G) (c d m : ℕ) :
    (a/b)^(coefficient m c d)=PreimageSigma.extract a b c d m := by
  unfold coefficient PreimageSigma.extract
  split
  · rfl
  · simp [zpow_neg,←inv_zpow,inv_div]
include L
theorem recover (pw : W) (y : H) (t c d : W) (a b : G) (ht : t.length=K.target)
    (hc : c.length=K.challenge) (hd : d.length=K.challenge) (ne : c≠d) :
    (extract K pw.length).M.run (encodeTuple [pw,D.dst y,t,c,D.src a,d,D.src b])=
      PMF.pure (encodeTuple [D.src (PreimageSigma.extract a b (value c) (value d) (Nat.card H))]) := by
  let ws := [pw,D.dst y,t,c,D.src a,d,D.src b]
  let q := a/b
  let v := coefficient (Nat.card H) (value c) (value d)
  obtain ⟨bound,slaw⟩ := L.scalar c d hc hd ne
  change K.scalar.run (encodeTuple [c,d])=PMF.pure (scalarWord K.magnitude v) at slaw
  rw [extract,bind_law _ _ _ _ ws (by simp [ws,sizes,L.srcLen,L.dstLen,ht,hc,hd])]
  change (K.divide.run (encodeTuple [D.src a,D.src b])).bind _=_
  rw [L.divide,PMF.pure_bind,bind_law _ _ _ _ _ (by simp [ws,sizes,L.srcLen,L.dstLen,ht,hc,hd])]
  change (K.scalar.run (encodeTuple [c,d])).bind _=_
  rw [slaw,PMF.pure_bind]
  let bits := toBits K.magnitude v.natAbs
  let sign := decide (v<0)
  have len : (scalarWord K.magnitude v).length=limbs2 1 K.magnitude :=
    (SigmaORView.len_report ([sign],bits)).trans (by simp [bits])
  let regs := scalarWord K.magnitude v::D.src q::ws
  have f1 := firstField_eval regs 0 [sign] bits rfl
  have f2 := secondField_eval regs 0 [sign] bits rfl
  have lb : bits.length=K.magnitude := by simp [bits]
  rw [lb] at f2
  change eval id (encodeTuple regs) regs (firstField 0 1)=[sign] at f1
  change eval id (encodeTuple regs) regs (secondField 0 1 K.magnitude)=bits at f2
  have arg : eval id (encodeTuple regs) regs (extArg K)=encodeTuple [D.src 1,D.src q,[sign],bits] := by
    simp only [extArg,eval_tuple,List.map_cons,List.map_nil,eval,List.map_id,L.one,f1,f2];rfl
  rw [bind_law _ _ _ _ regs (by simp [regs,ws,sizes,len,L.srcLen,L.dstLen,ht,hc,hd]),arg,
    L.actG _ _ sign bits (.inr lb),PMF.pure_bind]
  have vb : value bits=v.natAbs := ModArith.toBits_lt_val bound
  have grp : 1*(if sign then (q^(value bits))⁻¹ else q^(value bits))=PreimageSigma.extract a b (value c) (value d) (Nat.card H) := by
    simpa [sign,vb,←quotient,v,q] using power q v
  rw [grp]
  simpa [eval,output1] using route_run _ output1 (D.src (PreimageSigma.extract a b (value c) (value d) (Nat.card H))::regs)
    (by simp [regs,ws,sizes,len,L.srcLen,L.dstLen,ht,hc,hd])
end Foundations.HomSigmaTape
