import Definitions.Def_Foundations_BonehBoyenScheduleSetup

/-! Online signing from the serialized setup result. The responder reads only
the clear tag and encoded point in the next row. In the swapped embedding its
physical scalar evaluator rescales that point by the inverse nonce. -/
namespace Foundations.BonehBoyen.TicketSigning
open SigabaNeo SigabaNeo.Lattices.Algo Cslib PuncturedPoints AdaptiveForgery
def scalar (P : CP) (w : List Bool) : F P := val w
def enc (P : CP) (r : F P) (point : List Bool) := encodeTuple [P.val.curve.desc.encScalar r.val,point]
def sig (P : CP) (v : F P × F P) := enc P v.1 (P.val.g1 v.2.val)
def packed (P : CP) (v : F P × F P) := encodeTuple [P.val.g1 v.2.val,PuncturedTape.word P v.1]
private theorem parseTag (P : CP) (u : F P) : scalar P (PuncturedTape.word P u)=u := by
  rw [scalar,PuncturedTape.word,val_toBits,Nat.mod_eq_of_lt ((ZMod.val_lt u).trans Nat.lt_log2_self),ZMod.natCast_zmod_val]

noncomputable def reply (P : CP) (swap : Bool) (δ m : F P) (blob : List Bool) : PMF (Option (List Bool)) :=
  let fields := decodeTuple 2 blob
  let u := scalar P (fields.getD 1 [])
  let point := fields.getD 0 []
  if swap then
    if u=0 ∨ m+δ=0 then PMF.pure none else
      let r := (m+δ)/u
      ((CurveScalar.machine P.val.curve P.val.q.log2).M.run (encodeTuple
        [PuncturedTape.word P r⁻¹,point,P.val.g1 (0:F P).val])).map (fun v => some (enc P r v))
  else PMF.pure (some (enc P ((u-m)/δ) point))

theorem reply_run (P : CP) (swap : Bool) (δ m u v : F P) :
    reply P swap δ m (packed P (u,v))=PMF.pure (if swap && decide (u=0 ∨ m+δ=0)
      then none else some (sig P (RootSchedule.response swap δ m u v))) := by
  have parse := decodeTuple_encodeTuple [P.val.g1 v.val,PuncturedTape.word P u]
  simp only [List.length_cons,List.length_nil] at parse
  simp only [reply,packed,parse,List.getD_cons_zero,List.getD_cons_succ,parseTag]
  cases swap
  · simp [sig,RootSchedule.response]
  · by_cases bad : u=0 ∨ m+δ=0
    · simp [bad]
    · have h := (clock P ((m+δ)/u)⁻¹ v 0).2
      simp only [zero_add] at h
      simp only [ite_eq_right bad,PuncturedTape.word,h,PMF.pure_map,RootSchedule.response,sig,ite_true,smul_eq_mul]
      simp [bad]

noncomputable def port (P : CP) (p : Signature.Params) (swap : Bool) (δ : F P) (rows : List (List Bool))
    (q : Port) (j : Journal) : PMF (List Bool × Journal) :=
  if Signature.IsMsg p q.2 then match rows[j.length]? with
    | none => PMF.pure ([],j)
    | some blob => (reply P swap δ (scalar P q.2) blob).map (fun
      | none => ([],j)
      | some w => (w,j++[(q.2,w)]))
  else PMF.pure ([],j)

theorem port_run (P : CP) (p : Signature.Params) (swap : Bool) (δ : F P) (xs : List (F P × F P)) :
    port P p swap δ (xs.map (packed P))=RootSchedule.oracle p xs swap δ (scalar P) (sig P) := by
  funext q j
  by_cases legal : Signature.IsMsg p q.2
  · simp only [port,RootSchedule.oracle,ite_eq_left legal,List.getElem?_map]
    cases h : xs[j.length]? with
    | none => rfl
    | some v =>
      rcases v with ⟨u,v⟩
      simp only [Option.map_some,reply_run,PMF.pure_map]
      by_cases stop : (swap && decide (u=0 ∨ scalar P q.2+δ=0))=true
      · rw [if_pos stop,if_pos stop]
      · rw [if_neg stop,if_neg stop]
  · simp [port,RootSchedule.oracle,legal]

noncomputable def run (P : CP) (p : Signature.Params) (swap : Bool) (δ : F P) (n : ℕ) (A : Machine 1) (packet : List Bool) :=
  let fields := decodeTuple 2 packet
  A.runWith (port P p swap δ (decodeTuple n (fields.getD 1 []))) (encodeTuple [Signature.paramsWord p,fields.getD 0 []]) []

theorem adaptive (P : CP) (p : Signature.Params) (d : ℕ) (a b δ : F P) (us : List (F P)) (swap : Bool)
    (E : Evaluator P.val) (cap : us.length≤d) (good : -a∉us) (nz : δ≠0) (A : Machine 1) :
    ((ScheduleSetup.stage P d b δ us swap E).M.run (SlotQueue.rawWord P d a)).bind (run P p swap δ us.length A) =
      let h := b*ExceptionalSchedule.value us a
      let pk := SigningSetup.vk P true swap a δ h
      A.runWith (RootSchedule.reference p us swap a δ h (1:F P) (scalar P) (sig P)) (encodeTuple [Signature.paramsWord p,pk]) [] := by
  let h := b*ExceptionalSchedule.value us a
  let pk := SigningSetup.vk P true swap a δ h
  let rows := us.map (SlotWorker.row P a b us)
  have parse : decodeTuple 2 (encodeTuple [pk,encodeTuple rows])=[pk,encodeTuple rows] := decodeTuple_encodeTuple [pk,encodeTuple rows]
  have hdr : decodeTuple us.length (encodeTuple rows)=rows := by
    have e := decodeTuple_encodeTuple rows
    simpa only [rows,List.length_map] using e
  have slots : rows=(RootSchedule.slots a h (1:F P) us).map (packed P) := by
    simp [rows,RootSchedule.slots,h,packed,SlotWorker.row,List.map_map,Function.comp_def,smul_eq_mul]
  rw [ScheduleSetup.run P d a b δ us swap E cap good,PMF.pure_bind]
  change run P p swap δ us.length A (encodeTuple [pk,encodeTuple rows])=_
  rw [run,parse]
  change A.runWith (port P p swap δ (decodeTuple us.length (encodeTuple rows))) (encodeTuple [Signature.paramsWord p,pk]) []=_
  rw [hdr,slots,port_run]
  exact RootSchedule.transcript p us swap a δ h nz 1 (scalar P) (sig P) pk A
end Foundations.BonehBoyen.TicketSigning
