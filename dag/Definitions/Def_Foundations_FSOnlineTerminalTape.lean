import Definitions.Def_Foundations_FSGuestCandidate
import Definitions.Def_Foundations_FSOnlineExecution
import Definitions.Def_Foundations_FSHVZKPivotTape

/-! # Physical final verifier packets for online ROM soundness
The first tape validates the guest's full nested output. A valid candidate
triggers the final lookup on the statement and commitment; a malformed candidate
leaves the oracle and mark unchanged. The last tape attaches the returned
challenge to the three saved candidate fields. The resulting complete terminal
law includes both the public table and the single-session verifier mark. -/
namespace Foundations.FSOnlineTerminalTape
open SigabaNeo Cslib Turing MultiTapeTM ROM SigmaProtocol FiatShamirROMSound FSSoundDispatch FSFinalPort
open SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM Cascade.PacketRoute Cascade.PacketChain ShamirRoot Yao.PrepWriter
def frontW (n : ℕ) := tuple [field n 1,field n 2]
def backW (n : ℕ) := tuple [field n 2,field n 3,field n 4,field n 1]
noncomputable def front (n : ℕ) := route n [1,2,3] (frontW n)
noncomputable def back (n : ℕ) := route n [1,2,3,4] (backW n)
theorem front_run (n : ℕ) (y t z : ROM.Word) (fit : (encodeTuple [y,t,z]).length≤n) :
    (front n).M.run (encodeTuple [y,t,z])=PMF.pure (encodeTuple [y,t]) := by
  rw [front,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  have l (v : ROM.Word) (mem : v∈[y,t,z]) := List.take_of_length_le ((field_len _ v mem).trans fit)
  simp (config:={decide:=true}) [frontW,value_tuple,field,slice,env,port,ld,updApp,Function.update_apply,l y (by simp),l t (by simp)]
theorem back_run (n : ℕ) (c y t z : ROM.Word) (fit : (encodeTuple [c,y,t,z]).length≤n) :
    (back n).M.run (frame c++encodeTuple [y,t,z])=PMF.pure (encodeTuple [y,t,z,c]) := by
  change (back n).M.run (encodeTuple [c,y,t,z])=_
  rw [back,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  have l (v : ROM.Word) (mem : v∈[c,y,t,z]) := List.take_of_length_le ((field_len _ v mem).trans fit)
  simp (config:={decide:=true}) [backW,value_tuple,field,slice,env,port,ld,updApp,Function.update_apply,
    l y (by simp),l t (by simp),l z (by simp),l c (by simp)]
variable (h : ROM.Params) (A : Machine 1) (v : ROM.Word → PMF ROM.Word)
noncomputable def terminal (N B : ℕ) (sel : Bool) (w : ROM.Word) (s : St) :=
  ((FSGuestCandidate.machine B).run w).bind fun packet =>
    if packet=[] then PMF.pure ([],s) else
    ((front (8*(B+1))).M.run packet).bind fun q =>
      (FSOnlineExecution.selected h v N sel (0,q) s).bind fun a =>
        ((back (8*(B+h.outLen+1))).M.run (frame a.1++packet)).map (fun out => (out.take (cap h A),a.2))
private theorem fields (w y t z : ROM.Word) (eq : candidate w=some (y,t,z)) :
    y.length≤w.length ∧ t.length≤w.length ∧ z.length≤w.length := by
  rw [FSGuestCandidate.canonical] at eq
  split at eq
  · obtain ⟨rfl,rfl,rfl⟩ := (by simpa using eq : unframe w=y ∧ unframe (unframe (dropFrame w))=t ∧ unframe (dropFrame (unframe (dropFrame w)))=z)
    have a := FSTripleNormalize.head_le w
    have b := HashSignS.length_dropFrame_le w
    have c := FSTripleNormalize.head_le (dropFrame w)
    have d := FSTripleNormalize.head_le (unframe (dropFrame w))
    have e := HashSignS.length_dropFrame_le (unframe (dropFrame w))
    have f := FSTripleNormalize.head_le (dropFrame (unframe (dropFrame w)))
    omega
  · contradiction
private theorem replyWidth (q : Port) (s : St) (sel : Bool) (a : ROM.Word × St) (ok : FSOnlineExecution.Width h v)
    (cache : ∀ q c,s.1.table.lookup q=some c → c.length≤h.outLen) (mem : a∈(reply h v sel q s).support) :
    a.1.length≤h.outLen := by
  unfold reply at mem
  split at mem
  · obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
    exact (ok _ _ hc).le
  · obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
    unfold FSHistorySound.O at hx
    by_cases fit : q.2.length≤h.maxInput
    · cases e : s.1.table.lookup q.2 with
      | none =>
        rw [hash_fresh h true _ _ fit e] at hx
        obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
        exact (BitString.length_of_mem_support_uniformList hc).le
      | some c =>
        rw [hash_hit h true _ _ _ fit e] at hx
        obtain rfl := (PMF.mem_support_pure_iff ..).mp hx
        exact cache _ _ e
    · simp [ROM.hash,fit] at hx;subst x;simp
theorem law (N B : ℕ) (sel : Bool) (w : ROM.Word) (s : St) (fit : w.length≤B)
    (good : FSLocalHash.Good h N s.1) (width : FSOnlineExecution.Width h v)
    (cache : ∀ q c,s.1.table.lookup q=some c → c.length≤h.outLen) :
    terminal h A v N B sel w s=FSOnlineSound.terminal h A v sel w s := by
  rw [terminal,FSGuestCandidate.law _ _ fit,PMF.pure_bind,FSOnlineSound.terminal,FSNativeSession.finish]
  cases e : candidate w with
  | none => simp [FSGuestCandidate.emit,pack]
  | some r =>
    obtain ⟨y,t,z⟩ := r
    obtain ⟨hy,ht,hz⟩ := fields _ _ _ _ e
    have nz : encodeTuple [y,t,z]≠[] := by simp [encodeTuple_cons,frame]
    simp only [FSGuestCandidate.emit,if_neg nz,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,PMF.map_comp]
    rw [front_run _ _ _ _ (by simp [encodeTuple_cons,encodeTuple_nil];omega),PMF.pure_bind,
      FSOnlineExecution.correct _ _ _ _ _ _ good width,←PMF.bind_pure_comp]
    refine (if_neg nz).trans ?_
    apply Probability.PMF.bind_congr_on_support;intro a ha
    have l := replyWidth h v (0,encodeTuple [y,t]) s sel a width cache ha
    rw [back_run _ _ _ _ _ (by simp [encodeTuple_cons,encodeTuple_nil];omega),PMF.pure_map]
    rfl
end Foundations.FSOnlineTerminalTape
