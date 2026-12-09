import Definitions.Def_Foundations_RejectionCPA
import Definitions.Def_Foundations_RejectionCPAMachine

/-! For the encryption-query budget in Theorem 9.1, the outer host may be
arbitrary and its state may include a transcript, even on malformed requests.
An encryption call always reaches the host exactly once and clips the reply;
decryption is local. -/
namespace Foundations.RejectionCIRaw
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open RejectionAdmission RejectionCPA RejectionRouter AuthenticatedRejection
open RejectionForward (ports cap)

theorem enc_law {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool))
    (p : Cipher.Params) (one : Bool) (Q L B : ℕ) (q : List Bool) (cs : List (List Bool))
    (hq : q.length ≤ Q) (he : ∀ c ∈ cs, c.length ≤ L) (hl : (encodeTuple cs).length ≤ B)
    : Relay.FwdRuns O (encHandler p one Q L B) (Inline.layout (m := 3) q [] (encodeTuple cs))
      (fun u =>
        let yes := allow one Q p cs q
        (O (0,if yes then q else []) u).map fun r =>
          (Inline.layout q (if yes then r.1.take L else [])
            (encodeTuple (if yes then r.1.take L :: cs else cs)),r.2)) := by
  let yes := allow one Q p cs q
  let request := if yes then q else []
  let s := Inline.layout (m := 3) q [] (encodeTuple cs)
  let z := ready q (encodeTuple cs) yes L
  have hp : (XProg.prog (pre p one Q L)).law s = PMF.pure z := by
    simp [s,z,yes,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (pre_cf ..),run_pre _ _ _ _ _ _ hq he]
  have fits : Fits s (fun _ => cap Q L B) := by intro i; fin_cases i <;> simp [s,Inline.layout,cap] <;> omega
  have mid (v : Store 6) (hv : v ∈ ((XProg.prog (pre p one Q L)).law s).support) : v = z := by simpa [hp] using hv
  have hrq : request.length ≤ Q := by cases e : yes <;> simp [request,e,hq]
  have hh := fwdRuns_seq_query O (.prog (pre p one Q L)) (wf_of_lf _ (pre_lf ..))
    (fun _ => cap Q L B) 0 ports L Q (fun _ => request) (.prog (post L B))
    (wf_of_lf _ (post_lf ..)) (fun _ => cap Q L B) s fits
    (by intro v hv; rw [mid v hv]; exact ⟨rfl,hrq,rfl,rfl⟩)
    (by intro v hv w hw i; rw [mid v hv]; cases e : yes <;> fin_cases i <;>
        simp [z,ready,ports,tOut,Inline.layout,cap,MultiTapeTM.length_frame,e] <;> omega)
  unfold encHandler encClock
  convert hh using 1 <;> try rfl
  funext u
  rw [hp, PMF.pure_bind, ← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  simp only [Function.comp_apply,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (post_cf ..),
    ProbComp.eval_pure,PMF.pure_map]
  change PMF.pure _ = PMF.pure ((post L B).run (Function.update z 3 (r.1.take L)),r.2)
  rw [show z = ready q (encodeTuple cs) yes L from rfl,run_post _ _ _ _ _ _ (List.length_take_le ..) hl]
  cases h : yes <;> simp [← show yes = allow one Q p cs q from rfl,h,Prog.encodeTuple_cons]

noncomputable def joint {σ : Type} (p : Cipher.Params) (one : Bool) (T L : ℕ)
    (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) :
    Fin 2 × List Bool → StateT (History × σ) PMF (List Bool) := fun q (cs,s) =>
  if q.1 = 0 then
    let yes := allow one T p cs q.2
    (O (0,if yes then q.2 else []) s).map fun r =>
      (if yes then r.1.take L else [],if yes then r.1.take L :: cs else cs,r.2)
  else PMF.pure (rejectWord cs q.2,cs,s)

theorem keeps {σ : Type} (p : Cipher.Params) (one : Bool) (T L : ℕ) (hL : 1 ≤ L)
    (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) (q : Fin 2 × List Bool)
    (cs : History) (u : σ) (hs : invariant T L cs) (r : List Bool × History × σ)
    (hr : r ∈ (joint p one T L O q (cs,u)).support) :
    invariant T L r.2.1 ∧ r.1.length ≤ L := by
  simp only [joint] at hr
  split at hr
  · rw [PMF.mem_support_map_iff] at hr
    obtain ⟨a,ha,rfl⟩ := hr
    cases h : allow one T p cs q.2 with
    | false => simpa only [h,Bool.false_eq_true,ite_false,List.length_nil] using And.intro hs (Nat.zero_le L)
    | true =>
      have hn := (Bool.and_eq_true_iff.mp h).1
      simp only [decide_eq_true_eq] at hn
      have hT : cs.length < T := hn.trans_le (by cases one <;> simp [slots])
      simpa only [h,ite_true] using And.intro (show invariant T L (a.1.take L :: cs) from
        ⟨by simp [hT],by simpa using And.intro (List.length_take_le L a.1) hs.2⟩) (List.length_take_le L a.1)
  · rw [PMF.mem_support_pure_iff] at hr; subst r
    exact ⟨hs,by unfold rejectWord; split <;> simp_all⟩

theorem run {σ : Type} (p : Cipher.Params) (one : Bool) (Te : ℕ) (A : Machine 2)
    (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (u : σ) :
    (RejectionCPA.machine p one Te A).runWith O x u =
      (A.runWith (joint p one A.time (Te+1) O) x ([],u)).map (fun r => (r.1,r.2.2)) := by
  let T := A.time
  let L := Te+1
  let B := logCap T L
  apply InlineFwd.runWith_fwdMachine (handlers p one T L) A [] (limit p one T L) L O encodeTuple
    (invariant T L) (joint p one T L O)
  · intro o; by_cases he : o = 0
    · rw [handlers,if_pos he]; exact Nat.le_max_left (encClock p one T L B) (RejectionTape.clock (L+1) T B)
    · rw [handlers,if_neg he]; exact Nat.le_max_right (encClock p one T L B) (RejectionTape.clock (L+1) T B)
  · intro o q cs hq hs
    have hlog := storage T L cs hs
    by_cases he : o = 0
    · rw [handlers,if_pos he]
      convert enc_law O p one T L B q cs hq hs.2 hlog using 1
      funext u
      cases h : allow one T p cs q <;> simp [joint,he,h,PMF.map_comp,Function.comp_def]
    · rw [handlers,if_neg he]
      have hb : q.length ≤ B := hq.trans (Nat.le_add_left ..)
      convert RejectionTape.realizes O (L+1) T B cs q hs.1
        (fun c h => Nat.lt_succ_of_le (hs.2 c h)) hb hlog using 1
      funext u; simp [joint,he]
  · intro o q cs u hq hs r hr
    exact keeps p one T L (Nat.succ_pos _) O (o,q) cs u hs r hr
  · exact ⟨by simp,by simp⟩
  · rfl

end Foundations.RejectionCIRaw
