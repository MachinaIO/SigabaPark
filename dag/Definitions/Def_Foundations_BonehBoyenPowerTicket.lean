import Definitions.Def_Foundations_BonehBoyenPowerAccumulator
import Definitions.Def_Foundations_BonehBoyenPublicSchedule
import Definitions.Def_Foundations_BonehBoyenSearchWrapper

/-! Polynomial initialization directly on either native auxiliary-power ticket.
The fixed polynomial and blinding scalar are public to the reduction. Only
the input tape supplies the unknown-exponent powers. -/
namespace Foundations.BonehBoyen.PowerTicket
open SigabaNeo Cslib Pairing ShamirRoot RSAHashStages RSAHashWires PuncturedPoints
def rows (P : CP) (a b : F P) : List (F P) → List (PowerAccumulator.Row P)
  | [] => []
  | c::cs => (c,b)::rows P a (b*a) cs
def prep (P : CP) (n : ℕ) (cs : List (F P)) : Expr :=
  tuple [tuple [.literal (P.val.g1 0),.literal (cs.flatMap (PuncturedTape.word P)),
    .cat (.literal (P.val.g1 1)) (.take (n*PowerAccumulator.pw P) .input)]]
noncomputable def stage (P : CP) (d n : ℕ) (strong : Bool) (cs : List (F P)) :=
  ShamirRoot.seq (routeN (SearchWrapper.lengths P.val d strong).sum [] (prep P n cs)) (PowerAccumulator.machine P n)
private theorem count (P : CP) (a b : F P) (cs : List (F P)) : (rows P a b cs).length=cs.length := by
  induction cs generalizing b with | nil => rfl | cons c cs ih => simp [rows,ih]
private theorem coeffs (P : CP) (a b : F P) (cs : List (F P)) :
    (rows P a b cs).flatMap (PowerAccumulator.coeff P)=cs.flatMap (PuncturedTape.word P) := by
  induction cs generalizing b with | nil => rfl | cons c cs ih => simp [rows,ih,PowerAccumulator.coeff]
private theorem eval_rows (P : CP) (a b : F P) (cs : List (F P)) :
    PowerAccumulator.total P (rows P a b cs)=b*evalPoly a cs := by
  induction cs generalizing b with
  | nil => simp [PowerAccumulator.total,rows,evalPoly]
  | cons c cs ih =>
    change c*b+PowerAccumulator.total P (rows P a (b*a) cs)=b*(c+a*evalPoly a cs)
    rw [ih];ring
private theorem words (P : CP) (a : F P) (cs : List (F P)) (i : ℕ) :
    (rows P a (a^i) cs).flatMap (PowerAccumulator.point P)=
      (List.range cs.length).flatMap (fun j => P.val.g1 (a^(i+j)).val) := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [rows,List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,
      Nat.add_zero,PowerAccumulator.point,←pow_succ,ih]
    congr 1
    congr 1;funext k;simp [Function.comp_def,show i+1+k=i+k.succ by omega]
private theorem powWord (P : CP) (a : F P) (j : ℕ) :
    P.val.g1 (DLog.powMod a.val j P.val.q)=P.val.g1 (a^j).val := by
  rw [DLog.powMod_eq,←ZMod.val_natCast,Nat.cast_pow,ZMod.natCast_zmod_val]
private theorem takePowers (P : CP) (a : F P) (n d : ℕ) (h : n≤d) (rest : Word) :
    ((powers P.val a.val d)++rest).take (n*PowerAccumulator.pw P)=powers P.val a.val n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have len : (powers P.val a.val n).length=n*PowerAccumulator.pw P := by
    rw [←SearchWrapper.powerConcat,List.length_flatten,SearchWrapper.powerLengths];simp [PowerAccumulator.pw]
  rw [←len]
  simp only [powers,List.range_add,List.flatMap_append,List.append_assoc,List.take_append_length]
theorem run (P : CP) (d n : ℕ) (strong : Bool) (a : F P) (aux : ℕ) (cs : List (F P))
    (enough : n≤d) (len : cs.length=n+1) :
    (stage P d n strong cs).M.run (SearchWrapper.fields P.val d a.val aux strong).flatten=
      PMF.pure (P.val.g1 (evalPoly a cs).val) := by
  let raw := (SearchWrapper.fields P.val d a.val aux strong).flatten
  have hl : raw.length=(SearchWrapper.lengths P.val d strong).sum := by
    rw [show raw=_ from rfl,List.length_flatten,SearchWrapper.layout]
  have take : raw.take (n*PowerAccumulator.pw P)=powers P.val a.val n := by
    unfold raw SearchWrapper.fields
    rw [List.flatten_append,SearchWrapper.powerConcat];exact takePowers P a n d enough _
  let zs := rows P a 1 cs
  have pts : zs.flatMap (PowerAccumulator.point P)=P.val.g1 1++powers P.val a.val n := by
    have e := words P a cs 0
    rw [pow_zero,len,List.range_succ_eq_map] at e
    simp only [List.flatMap_cons,List.flatMap_map,Nat.zero_add,pow_zero] at e
    rw [e];simp [powers,powWord,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (prime P).out.one_lt]
  have init := routing _ [] (prep P n cs) raw hl
  have start : (routeN (SearchWrapper.lengths P.val d strong).sum [] (prep P n cs)).M.run raw=
      PMF.pure (encodeTuple [encodeTuple (PowerAccumulator.regs P 0 zs)]) := by
    rw [routeN,init];simp [prep,eval_tuple,eval,PowerAccumulator.regs,pts,zs,coeffs,take]
  apply (followed _ _ _ _ start).trans
  rw [PowerAccumulator.run _ _ _ zs (by simpa [zs,count] using len)]
  simp [zs,eval_rows]

theorem root (P : CP) (d : ℕ) (a blind : F P) (tags : List (F P)) (cap : tags.length≤d) :
    let cs := (ExceptionalSchedule.coefficients tags).map (blind*·)
    (stage P d tags.length true cs).M.run (SearchWrapper.fields P.val d a.val 0 true).flatten=
      PMF.pure (P.val.g1 (blind*ExceptionalSchedule.value tags a).val) := by
  have scale (cs : List (F P)) : evalPoly a (cs.map (blind*·))=blind*evalPoly a cs := by
    induction cs with
    | nil => simp [evalPoly]
    | cons c cs ih => simp only [List.map_cons,evalPoly,ih];ring
  dsimp only
  rw [run P _ _ _ a _ _ cap (by simp [PublicSchedule.coefficient_length]),scale,ExceptionalSchedule.eval_roots]
end Foundations.BonehBoyen.PowerTicket
