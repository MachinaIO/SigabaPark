import Definitions.Def_Foundations_AKEOnlineReachableView
import Definitions.Def_Foundations_AKEOnlineCipherHybrid

/-! The public state invariant also holds in the guarded double-dummy game,
where a journal hit, an unissued ticket, and a real decryption have distinct
private implementations. -/
namespace Foundations.AKEOnlineTerminalView
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKEOnlineClassifier AKEOnlinePublicIssuer AKEOnlineReachableView AKEOnlineCipherHybrid AKETicketJournal

private theorem cachedGood (g : Scheme) (b : Book) (s : Store) (i : ℕ) (st : Session) (w peer p q : W)
    (t : Ticket) (z : Event × Store) (old : Good s) (hz : z∈(cached g b s i st w peer p q t).support) : Good z.2 := by
  unfold cached at hz
  split at hz
  · rw [PMF.mem_support_pure_iff] at hz;subst z;exact finish _ _ _ _ true old
  · exact consumed _ _ _ _ _ _ _ _ _ _ hz old

private theorem receive (g : Scheme) (n : ℕ) (s : Store) (b : Book) (i : ℕ) (st : Session) (w : W)
    (z : Event × Store) (old : Good s) (hz : z∈(receiveRaw g n s b i st w).support) : Good z.2 := by
  unfold receiveRaw at hz
  repeat' split at hz
  all_goals first
    | exact delivery _ _ _ _ _ _ _ old hz
    | exact cachedGood _ _ _ _ _ _ _ _ _ _ _ old hz
    | rw [PMF.mem_support_pure_iff] at hz;subst z;exact finish _ _ _ _ false old

private theorem route (g : Scheme) (n : ℕ) (s : Store) (b : Book) (w : W) (z : Event × Store)
    (old : Good s) (hz : z∈(routeRaw g n s b w).support) : Good z.2 := by
  unfold routeRaw at hz
  repeat' split at hz
  all_goals first
    | exact receive _ _ _ _ _ _ _ _ old hz
    | rw [PMF.mem_support_pure_iff] at hz;subst z;exact old

theorem step (g : Scheme) (T n : ℕ) (left right : Bool) (s : Raw) (q : Fin 7 × W) (z : Event × Raw)
    (old : Good s.1) (hz : z∈((machine g T n left right).step q s).support) : Good z.2.1 := by
  have tick : Good {s.1 with ticks:=s.1.ticks+1} := update _ _ old rfl rfl rfl
  simp only [machine] at hz
  split at hz
  · unfold raw at hz
    split at hz
    · obtain ⟨⟨w,b⟩,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact ttpRow _ _ _ tick
    · obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      split at hr
      · exact route _ _ _ _ _ _ tick hr
      · exact AKEOnlineReachableView.step _ _ _ _ _ old hr
  · rw [PMF.mem_support_pure_iff] at hz;subst z;exact finish _ _ _ _ false tick

theorem reachable (g : Scheme) (T n : ℕ) (left right : Bool) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (z : W × Raw × List Record)
    (hz : z∈(A.runWith (deliver (machine g T n left right) pf (uniformWord g.keyLen) static ideal)
      input (({},[]),[])).support) : Good z.2.1.1 := by
  apply ProbOracleComp.runWith_invariant _ (fun st : Raw × List Record => Good st.1.1) _ _ _ AKEOnlineReachableView.empty z.1 z.2 hz
  intro q st hold a st' hit
  have h : st'.1∈((deliver (machine g T n left right) pf (uniformWord g.keyLen) static ideal q st).map
    (fun x => x.2.1)).support := (PMF.mem_support_map_iff ..).mpr ⟨(a,st'),hit,rfl⟩
  rw [observation] at h
  obtain ⟨x,hx,he⟩ := (PMF.mem_support_map_iff ..).mp h
  exact he ▸ step g T n left right _ _ _ hold hx

theorem classification (s : Store) (i : ℕ) (st : Session) (inp : W) (w : Waiting) (c : Claim)
    (old : Good s) (live : s.sessions[i]?=some st) (phase : waitFor st=some w)
    (parsed : candidate w inp=some c) :
    classify (write s i st .closed inp [] 2).log=(close (visible s) i c).result := by
  obtain ⟨xs,h⟩ := old.canonical
  have wait := old.waiting _ _ _ live phase
  have event := completion xs i inp w c (by simpa [visible,h] using wait) parsed
  have log : (write s i st .closed inp [] 2).log =
    encodeTuple (xs++[encodeTuple [unary 2,unary i,inp,[],unary 2]]) := by
    simp [write,trace,h,encodeTuple,List.flatMap_append]
  rw [log];simpa [visible,h,AKEPublicClassifier.parse] using event

end Foundations.AKEOnlineTerminalView
