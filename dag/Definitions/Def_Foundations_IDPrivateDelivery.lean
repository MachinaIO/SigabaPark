import Definitions.Def_Foundations_IDPrivateAnswers
import Definitions.Def_Foundations_IDPublicEmbedding
/-! # Honest public challenger as request delivery followed by a local continuation
One external reply is sampled for each forwarded request. Local executions
share no coins with the external verifier. -/
namespace Foundations.IDPrivateDelivery
open SigabaNeo Cslib IDHostCircuit IDPrivateAnswers IDPrivateRouter
open IDRepeatedHost (State Store publicHost readSlot)
def combine {r : ℕ} {τ : Type} (s : State r) (t : τ) : Bool × Store r × τ := (s.1,s.2,t)
def localState {r : ℕ} {τ : Type} (v : Bool × Store r × τ) : State r := (v.1,v.2.1)
def liftReply {r : ℕ} {τ : Type} (t : τ) (a : W × State r) := (a.1,combine a.2 t)
noncomputable def deliver {r : ℕ} {τ : Type} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk : W)
    (ch : Fin 4) (q : W) (s : State r) (t : τ) (O : Fin 4 × W → StateT τ PMF W) (req : Option W) :=
  match req with
  | none => (answer j p I vk ch q [] s).map (liftReply t)
  | some b => (O (ch,b) t).bind fun a => (answer j p I vk ch q a.1 s).map (liftReply a.2)
theorem equals (i : Job) {τ : Type} (p : ID.Params) (I : Impl ID.sig) (vk q : W) (ch : Fin 4)
    (s : State i.r) (t : τ) (O : Fin 4 × W → StateT τ PMF W) :
    deliver i.mark p I vk ch q s t O (request i ch s.1 q)=publicHost O i.mark p I vk (ch,q) (combine s t) := by
  by_cases c0 : ch=0
  · subst ch;cases h : s.1 <;> simp [deliver,request,answer,h,publicHost,combine,liftReply,PMF.pure_map,PMF.bind_pure_comp]
    all_goals rfl
  by_cases c1 : ch=1
  · subst ch;simp [deliver,request,answer,publicHost,combine,liftReply,IDPrivateHostSpace.begin,PMF.pure_map,PMF.bind_pure_comp]
    rfl
  by_cases ph : s.1=true
  · cases rd : readSlot (r:=i.r) q with
    | none =>
      have ne : q≠encodeTuple [unary i.mark,nth 1 q] := by intro e;have h := (IDMarkedDispatch.read_iff ..).mpr e;rw [rd] at h;contradiction
      simp [deliver,request,answer,c0,c1,ph,rd,ne,publicHost,combine,liftReply,PMF.pure_map]
    | some a =>
      obtain ⟨k,m⟩ := a
      have orig := (IDMarkedDispatch.read_iff ..).mp rd
      have val : nth 1 q=m := by rw [orig];simp [nth_tuple,List.getD]
      by_cases hit : k=i.mark
      · subst k
        have matchTag : q=encodeTuple [unary i.mark,nth 1 q] := val ▸ orig
        have chan : (if ch=2 then 2 else 3 : Fin 4)=ch := by split <;> omega
        simp only [request,publicHost,answer,combine,if_neg c0,if_neg c1,ph,ite_true,rd,
          (show decide (q=encodeTuple [unary i.mark,nth 1 q])=true from decide_eq_true matchTag),Bool.true_and,
          deliver,val,chan,PMF.pure_map,PMF.bind_pure_comp,liftReply]
        rw [if_pos (decide_eq_true orig)]
        rfl
      · have ne : q≠encodeTuple [unary i.mark,nth 1 q] := by
          intro e; have h := (IDMarkedDispatch.read_iff i.mark q _).mpr e;rw [rd] at h
          exact hit (congrArg Prod.fst (Option.some.inj h))
        simp [deliver,request,answer,c0,c1,ph,rd,ne,hit,publicHost,combine,liftReply,PMF.map_comp,Function.comp_def]
  · simp [deliver,request,answer,c0,c1,ph,publicHost,combine,liftReply,PMF.pure_map]
end Foundations.IDPrivateDelivery
