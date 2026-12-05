import Definitions.Def_Foundations_BonehBoyenPowerTicket
import Definitions.Def_Foundations_BonehBoyenCertifiedOutput
import Definitions.Def_Foundations_Cascade_PacketRoute

/-! Key material from the native hardness instance. The source commitment is
computed from its raw public powers, and the first twist field is copied from
the same ticket. One charged pairing gives the target commitment. -/
namespace Foundations.BonehBoyen.SigningSetup
open SigabaNeo Cslib Pairing PuncturedPoints RSAHashStages RSAHashWires ShamirRoot
def tw (P : CP) := 4*P.val.curve.width+1
def pick (P : CP) (d : ℕ) := tuple [.input,.take (tw P) (.drop (d*PowerAccumulator.pw P) .input)]
def commit (P : CP) := tuple [.reg 0,.literal (P.val.g2 (1 : F P).val)]
def key (P : CP) (bb swap : Bool) (δ : F P) :=
  if bb then if swap then tuple [.literal (P.val.g2 δ.val),.reg 2,.reg 0]
    else tuple [.reg 2,.literal (P.val.g2 δ.val),.reg 0]
  else tuple [.reg 2,.reg 0]
noncomputable def stage (P : CP) (d n : ℕ) (bb swap : Bool) (cs : List (F P)) (δ : F P) (E : Evaluator P.val) :=
  let N := (SearchWrapper.lengths P.val d bb).sum
  let L := [PowerAccumulator.pw P,tw P]
  ShamirRoot.seq (routeN N [] (pick P d)) (ShamirRoot.seq
    (first (bytes [N,tw P]) (PowerTicket.stage P d n bb cs))
    (ShamirRoot.seq (save L (commit P) ⟨E.machine,E.machine.cost,le_rfl⟩)
      (route (2*P.val.curve.width*P.val.n::L) (key P bb swap δ))))
def vk (P : CP) (bb swap : Bool) (a δ v : F P) :=
  if bb then if swap then encodeTuple [P.val.g2 δ.val,P.val.g2 a.val,P.val.gt v.val]
    else encodeTuple [P.val.g2 a.val,P.val.g2 δ.val,P.val.gt v.val]
  else encodeTuple [P.val.g2 a.val,P.val.gt v.val]

theorem run (P : CP) (d n : ℕ) (bb swap : Bool) (a δ : F P) (aux : ℕ) (cs : List (F P))
    (E : Evaluator P.val) (cap : n≤d) (len : cs.length=n+1) :
    (stage P d n bb swap cs δ E).M.run (SearchWrapper.fields P.val d a.val aux bb).flatten =
      PMF.pure (vk P bb swap a δ (evalPoly a cs)) := by
  let N := (SearchWrapper.lengths P.val d bb).sum
  let raw := (SearchWrapper.fields P.val d a.val aux bb).flatten
  let v := evalPoly a cs
  have sz : raw.length=N := by dsimp [raw,N];rw [List.length_flatten,SearchWrapper.layout]
  have powerLen : (powers P.val a.val d).length=d*PowerAccumulator.pw P := by
    rw [←SearchWrapper.powerConcat,List.length_flatten,SearchWrapper.powerLengths];simp [PowerAccumulator.pw]
  have twistLen (z : ℕ) : (P.val.g2 z).length=tw P := SearchWrapper.twistLen ..
  have slice : (raw.drop (d*PowerAccumulator.pw P)).take (tw P)=P.val.g2 a.val := by
    dsimp [raw,SearchWrapper.fields]
    rw [List.flatten_append,SearchWrapper.powerConcat,←powerLen,List.drop_append_length,←twistLen a.val]
    cases bb <;> simp [SearchWrapper.tailFields]
  have routed := routing N [] (pick P d) raw sz
  have one : (routeN N [] (pick P d)).M.run raw=PMF.pure (encodeTuple [raw,P.val.g2 a.val]) := by
    rw [routeN,routed];simp [pick,eval_tuple,eval,slice]
  have two := Cascade.PacketRoute.first_run (bytes [N,tw P]) (PowerTicket.stage P d n bb cs) raw [P.val.g2 a.val]
    (by rw [enc_len];simp [sz,twistLen])
  rw [PowerTicket.run P d n bb a aux cs cap len,PMF.pure_map] at two
  let ws := [P.val.g1 v.val,P.val.g2 a.val]
  have lw : ws.map List.length=[PowerAccumulator.pw P,tw P] := by simp [ws,twistLen];exact CurvePoint.point_len ..
  let machine : Stage := ⟨E.machine,E.machine.cost,le_rfl⟩
  have pair := E.law ⟨v.val,v.val_lt⟩ ⟨(1:F P).val,(1:F P).val_lt⟩
  change E.machine.run (encodeTuple [P.val.g1 v.val,P.val.g2 (1:F P).val])=PMF.pure (P.val.encGT (P.val.pair (pt P v) (CertifiedOutput.twistPt P 1))) at pair
  rw [CertifiedOutput.eval_pair,mul_one] at pair
  have three := save_run _ (commit P) machine ws (P.val.gt v.val) lw (by simpa [machine,commit,eval_tuple,eval,ws,CertifiedOutput.gt,Pairing.Params.gt] using pair)
  apply (followed _ _ _ _ one).trans
  apply (followed _ _ _ _ two).trans
  apply (followed _ _ _ _ three).trans
  rw [route_run _ _ _ (by rw [List.map_cons,lw,DBDHWrapper.gt_length])]
  cases bb <;> cases swap <;> simp [key,vk,ws,eval_tuple,eval,v]

theorem slot (P : CP) (d : ℕ) (a blind u : F P) (tags : List (F P)) (hu : u∈tags)
    (enough : tags.length≤d) (good : -a∉tags) :
    let cs := (ExceptionalSchedule.coefficients (tags.erase u)).map (blind*·)
    (PowerTicket.stage P d (tags.erase u).length true cs).M.run (SearchWrapper.fields P.val d a.val 0 true).flatten=
      PMF.pure (P.val.g1 ((blind*ExceptionalSchedule.value tags a)/(a+u)).val) := by
  have size : (tags.erase u).length≤d := (List.length_erase_le ..).trans enough
  dsimp only
  rw [PowerTicket.root P d a blind _ size]
  have perm := List.perm_cons_erase hu
  have eq : ExceptionalSchedule.value tags a=(a+u)*ExceptionalSchedule.value (tags.erase u) a := by
    simpa only [ExceptionalSchedule.value,List.map_cons,List.prod_cons] using (perm.map (fun x => a+x)).prod_eq
  have nz : a+u≠0 := by intro z;exact good ((show -a=u by linear_combination -z) ▸ hu)
  rw [eq,show blind*((a+u)*ExceptionalSchedule.value (tags.erase u) a)/(a+u)=blind*ExceptionalSchedule.value (tags.erase u) a by field_simp]
end Foundations.BonehBoyen.SigningSetup
