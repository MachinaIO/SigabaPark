import Definitions.Def_Foundations_BonehBoyenTicketSigning
import Definitions.Def_Foundations_BonehBoyenKDFGate

/-! The strong-signature polynomial game from an actual d-CDH input. Each
ordinary message uses a source-power accumulator on its synthetic quotient.
The master-message test compares public twist encodings. -/
namespace Foundations.BonehBoyen.StrongTicketSigning
open SigabaNeo Cslib PuncturedPoints AdaptiveForgery
private theorem division (P : CP) (m a : F P) (l : List (F P)) :
    (divideAt m l).1=evalPoly m l ∧ (divideAt m l).2.length=l.length-1 ∧
    evalPoly a (divideAt m l).2=quotientEval a m l := by
  induction l with
  | nil => simp [divideAt,evalPoly,quotientEval]
  | cons c l ih =>
    cases l with
    | nil => simp [divideAt,evalPoly,quotientEval]
    | cons k l =>
      simp only [divideAt,List.length_cons,evalPoly,quotientEval] at ih ⊢
      exact ⟨by rw [ih.1],by omega,by rw [ih.1,ih.2.2]⟩

noncomputable def answer (P : CP) (d n : ℕ) (cs : List (F P)) (raw twist w : List Bool) :=
  let m := TicketSigning.scalar P w
  let qr := divideAt m cs
  if P.val.g2 m.val=twist then PMF.pure (TicketSigning.enc P qr.1 (P.val.g1 0))
  else ((PowerTicket.stage P d n false qr.2).M.run raw).map (TicketSigning.enc P qr.1)

theorem response (P : CP) (d n : ℕ) (cs : List (F P)) (a : F P) (aux : ℕ) (w : List Bool)
    (cap : n+1≤d) (len : cs.length=n+2) :
    let m := TicketSigning.scalar P w
    answer P d n cs (SearchWrapper.fields P.val d a.val aux false).flatten (P.val.g2 a.val) w =
      PMF.pure (TicketSigning.sig P (sgSign a (evalPoly a cs) m (evalPoly m cs))) := by
  let m := TicketSigning.scalar P w
  have div := division P m a cs
  have inj (eq : P.val.g2 m.val=P.val.g2 a.val) : m=a :=
    ZMod.val_injective _ (congrArg Fin.val (BLSKeyEncoding.unique P (KDFGate.scalar P m) (KDFGate.scalar P a) eq))
  have quo := PowerTicket.run P d n false a aux (divideAt m cs).2 (by omega) (by omega)
  change (if P.val.g2 m.val=P.val.g2 a.val then _ else _)=_
  by_cases hit : a=m
  · rw [hit,if_pos rfl];simp [TicketSigning.sig,sgSign,hit,div.1,m]
  · rw [if_neg (fun eq => hit (inj eq).symm),quo,PMF.pure_map,div.1,div.2.2]
    have e : (evalPoly a cs-evalPoly m cs)/(a-m)=quotientEval a m cs := by
      apply (div_eq_iff (sub_ne_zero.mpr hit)).mpr
      simpa only [mul_comm] using ForgeryOutput.quotient_difference a m cs
    change _=PMF.pure (TicketSigning.sig P (sgSign a (evalPoly a cs) m (evalPoly m cs)))
    rw [sgSign,if_neg hit,TicketSigning.sig,e]

noncomputable def run (P : CP) (p : Signature.Params) (I : Impl Signature.sig) (d n Q : ℕ) (cs : List (F P))
    (E : Evaluator P.val) (A : Machine 1) (raw : List Bool) :=
  ((SigningSetup.stage P d (n+1) false false cs 0 E).M.run raw).bind fun pk =>
    let twist := (decodeTuple 2 pk).getD 0 []
    (A.runWith (oracle p Q (answer P d n cs raw twist)) (encodeTuple [Signature.paramsWord p,pk]) []).bind (verdict p I pk)

theorem adaptive (P : CP) (p : Signature.Params) (I : Impl Signature.sig) (d n Q : ℕ) (cs : List (F P))
    (a : F P) (aux : ℕ) (E : Evaluator P.val) (cap : n+1≤d) (len : cs.length=n+2) (A : Machine 1) :
    let pk := SigningSetup.vk P false false a 0 (evalPoly a cs)
    run P p I d n Q cs E A (SearchWrapper.fields P.val d a.val aux false).flatten =
      (A.runWith (oracle p Q (fun w => let m := TicketSigning.scalar P w
        PMF.pure (TicketSigning.sig P (sgSign a (evalPoly a cs) m (evalPoly m cs)))))
        (encodeTuple [Signature.paramsWord p,pk]) []).bind (verdict p I pk) := by
  let pk := SigningSetup.vk P false false a 0 (evalPoly a cs)
  have eq : (decodeTuple 2 pk).getD 0 []=P.val.g2 a.val := by
    have h : decodeTuple 2 (encodeTuple [P.val.g2 a.val,P.val.gt (evalPoly a cs).val])=_ := decodeTuple_encodeTuple [P.val.g2 a.val,P.val.gt (evalPoly a cs).val]
    change (decodeTuple 2 (encodeTuple [P.val.g2 a.val,P.val.gt (evalPoly a cs).val])).getD 0 []=_
    rw [h];rfl
  rw [run,SigningSetup.run P d (n+1) false false a 0 aux cs E cap len,PMF.pure_bind]
  change (A.runWith (oracle p Q (answer P d n cs _ ((decodeTuple 2 pk).getD 0 []))) _ []).bind _=_
  rw [eq,funext (fun w => response P d n cs a aux w cap len)]
end Foundations.BonehBoyen.StrongTicketSigning
