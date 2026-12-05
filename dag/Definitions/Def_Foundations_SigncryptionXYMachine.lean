import Definitions.Def_Foundations_SigncryptionXYTape
import Definitions.Def_Foundations_ThresholdOracleClock
import Definitions.Def_Foundations_SchnorrID_LawsVoid

/-! # Chosen-identity tape wrapper with a private ROM algorithm call
The wrapper accepts the selected identities, keys and serialized request
as runtime data. A closed routing machine emits the exact primitive input
or the empty rejection word. Its output channel invokes the original ROM
implementation, preserving its full hash table and both histories. -/
namespace Foundations.SigncryptionXYMachine
open SigabaNeo Cslib ROM Signcryption SigncryptionXYTape
def alg (enc : Bool) := if enc then Alg.enc else Alg.dec
noncomputable def response (p : Signcryption.Params) (enc : Bool) (w : Word) : Word :=
  let m := (decodeTuple 1 w).getD 0 []
  if enc then m else decAnswer p m

noncomputable def execute (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (enc : Bool) (q : Fin 1 × Word) (s : ROM.State) : PMF (Word × ROM.State) :=
  if q.2=[] then PMF.pure ([],s) else
    ((i.machine (alg enc)).runWith (fun k => ROM.hash h false k.2) q.2 s).map (Prod.map (response p enc) id)

def limit (i : ROMSigncryption.Implementation) (enc : Bool) := (i.machine (alg enc)).time+1
noncomputable def wrapper (p : Signcryption.Params) (i : ROMSigncryption.Implementation) (enc : Bool) (Q : ℕ) :=
  OutQ.outQuery (ThresholdOracleClock.machine (SigncryptionXYTape.machine p enc Q)) (limit i enc)

theorem outputBound (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (enc : Bool) (q : Fin 1 × Word) (s : ROM.State) (r : Word × ROM.State) (hr : r∈(execute h p i enc q s).support) :
    r.1.length≤limit i enc := by
  unfold execute at hr
  split at hr
  · rw [PMF.mem_support_pure_iff] at hr; simp [hr]
  · obtain ⟨⟨w,s'⟩,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    have len := (i.machine (alg enc)).machine.length_output_runOracle_le (fun k => ROM.hash h false k.2)
      _ _ w s s' hw
    have field := SchnorrID.length_getD_decodeTuple_le 1 0 w
    cases enc <;> simp only [Prod.map_fst, response,Bool.false_eq_true,ite_false,ite_true]
    · unfold decAnswer
      split <;> simp only [List.length_cons,List.length_nil, limit] <;> omega
    · unfold limit;omega

theorem call (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (enc : Bool) (Q : ℕ) (S R skS skR q : Word) (s : ROM.State)
    (sz : ∀ z∈[paramsWord p,S,R,skS,skR,q],z.length≤Q) :
    (wrapper p i enc Q).runWith (execute h p i enc) (encodeTuple [paramsWord p,S,R,skS,skR,q]) s =
      execute h p i enc (0,plan p enc (paramsWord p) S R skS skR q) s := by
  rw [wrapper,OutQ.runWith_outQuery _ _ _ _ _ (ThresholdOracleClock.halts _ _ _ _)
    (fun w st r hr => outputBound h p i enc _ st r hr),ThresholdOracleClock.law,LamportR.runWith_closed,
    evaluated _ _ _ _ _ _ _ _ _ sz,PMF.pure_map,PMF.pure_bind]
  rfl

theorem primitive (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (enc : Bool) (a b pk v key : Word) (s : ROM.State) :
    execute h p i enc (0,encodeTuple (fields enc (paramsWord p) key a b pk v)) s =
    if enc then ROMSigncryption.encrypt h p i key a pk b v s
    else (ROMSigncryption.decrypt h p i pk a key b v s).map (Prod.map (decAnswer p) id) := by
  have raw (op : Alg) (xs : List Word) :
      i.out1 h op (paramsWord p) xs s =
        ((i.machine op).runWith (fun k => ROM.hash h false k.2) (encodeTuple (paramsWord p::xs)) s).map
          (Prod.map (fun w => (decodeTuple (sig op).outputs.length w).getD 0 []) id) := by
    change ((i.run h op (paramsWord p) xs s).bind _) = _
    rw [ROM.Impl.run,PMF.bind_map,← PMF.bind_pure_comp]
    rfl
  have nonempty : encodeTuple (fields enc (paramsWord p) key a b pk v) ≠ [] := by
    intro e
    have le := congrArg List.length e
    cases enc <;> simp [fields,GGM.length_encodeTuple'] at le
  simp only [execute, nonempty, ite_false]
  cases enc <;> simp only [alg,fields,Bool.false_eq_true,ite_false,ite_true,ROMSigncryption.encrypt,
    ROMSigncryption.decrypt,raw,PMF.map_comp] <;> rfl

noncomputable def jointCall (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (enc : Bool) (Q : ℕ) (q : Word) (st : GameState × ROM.State) : PMF (Word × GameState × ROM.State) :=
  match st.1.ids with
  | none => PMF.pure ([],st)
  | some (S,R) => ((wrapper p i enc Q).runWith (execute h p i enc)
      (encodeTuple [paramsWord p,S,R,st.1.keyS.2,st.1.keyR.2,q]) st.2).map fun r => (r.1,st.1,r.2)

theorem gameCall (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (enc cca forward b : Bool) (Q : ℕ) (q : Word) (st : GameState × ROM.State)
    (sz : ∀ S R,st.1.ids=some (S,R) → ∀ z∈[paramsWord p,S,R,st.1.keyS.2,st.1.keyR.2,q],z.length≤Q) :
    jointCall h p i enc Q q st = ROMSigncryption.handler h p i cca forward b
      ((if enc then xyEncOp else xyDecOp),q) st := by
  unfold jointCall ROMSigncryption.handler
  cases ids : st.1.ids with
  | none => cases enc <;> simp [ids,xyEncOp,xyDecOp,selectOp,srEncOp,srDecOp]
  | some pair =>
    obtain ⟨S,R⟩ := pair
    dsimp only
    rw [call _ _ _ _ _ _ _ _ _ _ _ (sz _ _ ids)]
    cases dec : decodeArgs 4 q with
    | none => cases enc <;> simp [plan,dec,execute,ids,xyEncOp,xyDecOp,selectOp,srEncOp,srDecOp]
    | some xs =>
      rcases xs with _|⟨a,_|⟨b',_|⟨pk,_|⟨v,_|⟨_,_⟩⟩⟩⟩⟩
      all_goals try (cases enc <;> simp [plan,dec,execute,ids,xyEncOp,xyDecOp,selectOp,srEncOp,srDecOp];done)
      have empty (e : Bool) : execute h p i e (0,[]) st.2=PMF.pure ([],st.2) := by simp [execute]
      cases enc <;> simp only [plan,dec,dispatch,Bool.false_eq_true,ite_false,ite_true] <;>
        by_cases ha : a=S <;> by_cases har : a=R <;> by_cases hb : b'=S <;> by_cases hbr : b'=R <;>
        simp_all [ids,xyEncOp,xyDecOp,selectOp,srEncOp,srDecOp,IsId,IsMsg,HasLen,Prod.ext_iff,
          primitive,PMF.map_comp,Function.comp_def] <;> split_ifs <;>
          simp_all [primitive,PMF.map_comp,Function.comp_def]

theorem cost (p : Signcryption.Params) (i : ROMSigncryption.Implementation) (enc : Bool) (Q : ℕ) :
    let D := GGMHM.KM*(12*Q+6+6*(8*(Q+1)+2)+((5*(8*Q+4)+9)*(Q+1)^4+1)+1000*(Q+1)+2)^2
    (wrapper p i enc Q).cost ≤ (limit i enc+29)*(2*(D+2)^2*D) := by
  dsimp only
  apply (OutQ.cost_outQuery_le ..).trans
  apply Nat.mul_le_mul_left
  apply (ThresholdOracleClock.cost _).trans
  have hc := budget p enc Q
  have ht := (SigncryptionXYTape.machine p enc Q).time_le_cost.trans hc
  gcongr

end Foundations.SigncryptionXYMachine
