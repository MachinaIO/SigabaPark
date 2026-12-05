import Definitions.Def_Foundations_IDDirectSlotPort
import Definitions.Def_Foundations_IDDirectPublicViews
/-! # One repeated verifier implements the three-channel direct game
The embedded machine never obtains a prover transcript. Initialization, return
of each ordinary verifier response and the final honest key distribution agree
with the unrestricted original direct impersonator. -/
namespace Foundations.IDDirectSlotGame
open SigabaNeo Cslib IDDirectSlotPort IDRepeatedHost SchnorrID
def lift (s : ID.GameState) : State 1 := (s.impersonating,fun _ => s)
def Inv (s : ID.GameState) := IDHonestReply.Inv s ∧ (s.impersonating=false → s={})
private theorem ordinary_eq (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (q : Fin 3 × W) :
    odir p I vk sk q=ordinary p I vk sk (q.1.succ,q.2) := by
  rcases q with ⟨j,w⟩;fin_cases j <;> rfl
private theorem inactive (p : ID.Params) (I : Impl ID.sig) (vk sk w : W) (j : Fin 3) (ne : j≠0) :
    odir p I vk sk (j,w) {}=PMF.pure ([],{}) := by
  fin_cases j
  · contradiction
  · rfl
  · change odir p I vk sk (2,w) {}=_
    rw [odir_two];repeat' split <;> simp [List.getD]
private theorem phase (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (q : Fin 3 × W) (s : ID.GameState)
    (v : W × ID.GameState) (hv : v∈(odir p I vk sk q s).support) (active : s.impersonating=true) : v.2.impersonating=true := by
  rcases q with ⟨j,w⟩
  fin_cases j
  · change v∈(odir p I vk sk (0,w) s).support at hv
    rw [odir_zero,PMF.mem_support_pure_iff] at hv;subst v;rfl
  · change v∈(odir p I vk sk (1,w) s).support at hv
    rw [odir_one] at hv
    split at hv
    · obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv;exact active
    · rw [PMF.mem_support_pure_iff] at hv;subst v;exact active
  · change v∈(odir p I vk sk (2,w) s).support at hv
    rw [odir_two] at hv
    all_goals repeat' split at hv
    all_goals first | obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv | obtain rfl := (PMF.mem_support_pure_iff ..).mp hv
    all_goals first | exact active | rfl
private theorem valid (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (q : Fin 3 × W) (s : ID.GameState)
    (hs : Inv s) (v : W × ID.GameState) (hv : v∈(odir p I vk sk q s).support) :
    Inv v.2 ∧ v.1.length≤IDHonestReply.limit I := by
  have h := IDHonestReply.step p I vk sk (q.1.succ,q.2) s hs.1 v ((ordinary_eq p I vk sk q) ▸ hv)
  refine ⟨⟨h.1,?_⟩,h.2⟩
  intro off
  cases a : s.impersonating with
  | true => simp [phase p I vk sk q s v hv a] at off
  | false =>
    have empty := hs.2 a
    subst s
    rcases q with ⟨j,w⟩
    by_cases e : j=0
    · subst j;rw [odir_zero,PMF.mem_support_pure_iff] at hv;subst v;contradiction
    · rw [inactive p I vk sk w j e,PMF.mem_support_pure_iff] at hv;subst v;rfl
private theorem routed (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (q : Fin 3 × W) (s : ID.GameState) (hs : Inv s) :
    host p (IDDirectPublicViews.protocol I) vk sk (q.1.succ,payload q.1 q.2) (lift s)=
      (odir p I vk sk q s).map (fun a => (a.1,lift a.2)) := by
  rcases q with ⟨j,w⟩
  by_cases e : j=0
  · subst j;simp [host,payload,lift,beginSlot,odir_zero]
  · have rd := (IDMarkedDispatch.read_iff (0 : Fin 1) (encodeTuple [[],w]) w).mpr rfl
    have tag : payload j w=encodeTuple [[],w] := if_neg e
    cases a : s.impersonating with
    | false =>
      have empty := hs.2 a
      subst s
      rw [inactive p I vk sk w j e,PMF.pure_map]
      fin_cases j <;> first | contradiction | rfl
    | true =>
      have call : host p (IDDirectPublicViews.protocol I) vk sk (j.succ,payload j w) (lift s)=
          (odir p I vk sk (j,w) s).map (fun v => (v.1,true,Function.update (fun _ : Fin 1 => s) 0 v.2)) := by
        rw [tag];fin_cases j <;> first | contradiction | simp [host,lift,a,rd,single,odir,IDDirectPublicViews.protocol];rfl
      rw [call]
      apply Probability.PMF.map_congr_on_support
      intro v hv
      have ph := phase p I vk sk _ s v hv a
      simp only [lift,ph,Prod.mk.injEq,true_and]
      funext k;fin_cases k;simp
theorem experiment (p : ID.Params) (I : Impl ID.sig) (A : Machine 3) :
    (real 1 p (IDDirectPublicViews.protocol I) (machine A (IDHonestReply.limit I))).map
      (fun a => (winner a.2.2).isSome)=(ID.exp p I ID.Attack.direct A).map (fun a => a.2.won) := by
  unfold real ID.exp
  rw [IDDirectPublicViews.keygen,PMF.map_bind,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k _
  let O := host (r:=1) p (IDDirectPublicViews.protocol I) k.1 k.2
  let H := odir p I k.1 k.2
  let L := IDHonestReply.limit I
  have h := SchnorrID.runWith_stateMap_inv H (oracle O L) lift Inv (by
    intro q s hs
    rw [oracle,show O (q.1.succ,payload q.1 q.2) (lift s)=_ from routed p I k.1 k.2 q s hs,PMF.map_comp]
    apply Probability.PMF.map_congr_on_support
    intro v hv
    exact Prod.ext (List.take_of_length_le ((valid p I k.1 k.2 q s hs v hv).2)) rfl)
    (fun q s hs v hv => (valid p I k.1 k.2 q s hs v hv).1) (A.machine.runOracle A.time (IDRelayGame.input p k.1)) {} (by exact ⟨⟨rfl,by decide⟩,fun _ => rfl⟩)
  rw [IDDirectSlotPort.run]
  change ((A.runWith (oracle O L) _ (lift {})).map _)=(A.runWith H _ {}).map _
  change A.runWith (oracle O L) _ (lift {})=(A.runWith H _ {}).map _ at h
  rw [h,PMF.map_comp]
  apply congrArg (fun f => (A.runWith H (IDRelayGame.input p k.1) {}).map f)
  funext v;simp [Function.comp_def,winner,lift,List.finRange_succ];cases v.2.won <;> rfl
end Foundations.IDDirectSlotGame
