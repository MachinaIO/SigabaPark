import Definitions.Def_Foundations_MultiReplyCollision
import Definitions.Def_Foundations_CommonSuffixBound

/-! # The common-suffix distinguisher in the native prefix-free PRF game
Every scheduled request is fresh, valid and prefix-compatible with the table.
The machine therefore receives one independent ideal tag per input. -/
namespace Foundations.CommonSuffixMachine
open SigabaNeo Cslib HashExtensionBlock PrefixFreePRF
open HashExtensionPair (value admissible extendable)
abbrev Table := List (Msg × W)

noncomputable def draws (g : Msg → PMF W) : List Msg → PMF (List W)
  | [] => PMF.pure []
  | m::ms => (g m).bind fun y => (draws g ms).map (y::·)

theorem scheduleLaw (p : Params) (g : Msg → PMF W) (ms : List Msg) (st : Table)
    (valid : ∀ m∈ms, m≠[] ∧ IsInput p m) (uniq : ms.Nodup)
    (compatible : ∀ a∈ms, ∀ b∈ms, ¬ProperPrefix a b)
    (hist : ∀ a∈ms, ∀ z∈st, a≠z.1 ∧ ¬ProperPrefix a z.1 ∧ ¬ProperPrefix z.1 a)
    (wf : ∀ m∈ms, ∀ y∈(g m).support,y.length=p.outLen) :
    (FixedScheduleMachine.answers (pfOracle p g) p.outLen (ms.map encodeTuple) st).map Prod.fst =
      (draws g ms).map List.flatten := by
  induction ms generalizing st with
  | nil => simp [FixedScheduleMachine.answers,draws,PMF.pure_map]
  | cons m ms ih =>
    obtain ⟨hm,hd⟩ := List.nodup_cons.mp uniq
    have hv := valid m (.head ..)
    have fresh : st.find? (fun z => decide (z.1=m)) = none := by
      apply List.find?_eq_none.mpr
      intro z hz
      simp [(hist m (.head ..) z hz).1.symm]
    have prior : ∀ z∈st, ¬ProperPrefix m z.1 ∧ ¬ProperPrefix z.1 m := fun z hz => (hist m (.head ..) z hz).2
    have ask : pfOracle p g (0,encodeTuple m) st = (g m).map fun y => (y,st++[(m,y)]) := by
      simp only [pfOracle,EncodedPRFPrefixGame.decode_tuple,if_pos (show m ≠ [] ∧ IsInput p m ∧ ∀ e∈st, ¬ProperPrefix m e.1 ∧ ¬ProperPrefix e.1 m from ⟨hv.1,hv.2,prior⟩),fresh]
    simp only [List.map_cons,FixedScheduleMachine.answers,ask,PMF.bind_map,PMF.map_bind,draws,PMF.map_comp,Function.comp_def]
    apply Probability.PMF.bind_congr_on_support
    intro y hy
    have tailLaw := ih (st++[(m,y)]) (fun x h => valid x (.tail _ h)) hd
      (fun x hx z hz => compatible x (.tail _ hx) z (.tail _ hz)) (by
        intro a ha z hz
        rcases List.mem_append.mp hz with prev | now
        · exact hist a (.tail _ ha) z prev
        · have eq := List.mem_singleton.mp now
          subst z
          exact ⟨fun e => hm (by simpa only [show a = m from e] using ha),compatible a (.tail _ ha) m (.head ..),compatible m (.head ..) a (.tail _ ha)⟩)
      (fun x h => wf x (.tail _ h))
    have eq := congrArg (PMF.map (y++·)) tailLaw
    simpa [PMF.map_comp,Function.comp_def,List.take_of_length_le (wf m (.head ..) y hy).le] using eq

theorem draws_valid (p : Params) (g : Msg → PMF W) (ms : List Msg)
    (wf : ∀ m∈ms, ∀ y∈(g m).support,y.length=p.outLen) (ys : List W) (hy : ys ∈ (draws g ms).support) :
    ys.length = ms.length ∧ ∀ y∈ys,y.length=p.outLen := by
  induction ms generalizing ys with
  | nil => have eq : ys=[] := (PMF.mem_support_pure_iff ..).mp hy; simp [eq]
  | cons m ms ih =>
    rcases (PMF.mem_support_bind_iff ..).mp hy with ⟨y,hmem,tail⟩
    rcases (PMF.mem_support_map_iff ..).mp tail with ⟨zs,hz,rfl⟩
    have hs := ih (fun x h => wf x (.tail _ h)) zs hz
    exact ⟨congrArg Nat.succ hs.1,fun w hw => (List.mem_cons.mp hw).elim (fun eq => eq ▸ wf m (.head ..) y hmem) (hs.2 w)⟩

noncomputable def probe (p : Params) (ms : List Msg) :=
  FixedScheduleMachine.scan (ms.map encodeTuple) p.outLen (MultiReplyCollision.machine p.outLen ms.length)

theorem prob_output (p : Params) (g : Msg → PMF W) (ms : List Msg)
    (valid : ∀ m∈ms,m≠[] ∧ IsInput p m) (uniq : ms.Nodup)
    (compatible : ∀ a∈ms,∀ b∈ms,¬ProperPrefix a b)
    (wf : ∀ m∈ms,∀ y∈(g m).support,y.length=p.outLen) (input : W) :
    ((probe p ms).runWith (pfOracle p g) input []).map Prod.fst =
      (draws g ms).map fun ys => [decide (¬ys.Nodup)] := by
  rw [probe,FixedScheduleMachine.scan_run,PMF.map_bind]
  let d := FixedScheduleMachine.answers (pfOracle p g) p.outLen (ms.map encodeTuple) []
  have law := scheduleLaw p g ms [] valid uniq compatible (by simp) wf
  calc
    _ = (d.map Prod.fst).bind (MultiReplyCollision.machine p.outLen ms.length).run := by
      rw [PMF.bind_map]
      apply congrArg (PMF.bind d)
      funext z
      rw [PMF.map_comp]; exact PMF.map_id _
    _ = _ := by
      rw [show d.map Prod.fst = _ from law,PMF.bind_map,← PMF.bind_pure_comp]
      apply Probability.PMF.bind_congr_on_support
      intro y hy
      obtain ⟨sz,wd⟩ := draws_valid p g ms wf y hy
      exact MultiReplyCollision.machine_run _ _ _ sz wd

end Foundations.CommonSuffixMachine
