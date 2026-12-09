import Definitions.Def_Foundations_FSFinalPort
import Definitions.Def_Foundations_FSAdaptiveMachine

/-! # Online Fiat–Shamir soundness verifier at a tagged query
Before sampling the interactive challenge the service receives the addressed
statement and commitment. Ordinary calls use the shared lazy oracle. The
single selected fresh call installs the verifier reply and retains that
address and value. No continuation or private coin is stored by the service.
-/
namespace Foundations.FSSoundDispatch
open Cslib SigabaNeo ROM FSHistorySound FSSavedRun FiatShamirROMSound
open scoped ENNReal
abbrev Mark := Option (Word × Word)
abbrev St := ROM.State × Mark
noncomputable def reply (h : ROM.Params) (verifier : Word → PMF Word) (sel : Bool) (q : Port) (s : St) : PMF (Word × St) :=
  if sel && fresh h q s.1 then (verifier q.2).map (fun c => (c,install q s.1 c,some (q.2,c)))
  else (O h q s.1).map (fun a => (a.1,a.2,s.2))

def remember (h : ROM.Params) (sel : Bool) (q : Port) (s : St) (r : Word × ROM.State) : Word × St :=
  (r.1,r.2,if sel && fresh h q s.1 then some (q.2,r.1) else s.2)

theorem uniform (h : ROM.Params) (sel : Bool) (q : Port) (s : St) :
    reply h (fun _ => uniformWord h.outLen) sel q s=(O h q s.1).map (remember h sel q s) := by
  unfold reply remember;by_cases hit : sel && fresh h q s.1
  · have fr : fresh h q s.1=true := by simpa only [Bool.and_eq_true] using (show sel=true ∧ fresh h q s.1=true from by simpa only [Bool.and_eq_true] using hit) |>.2
    simp only [hit,ite_true,draw h q s.1 fr,PMF.map_comp];rfl
  · simp only [Bool.eq_false_iff.mpr hit,Bool.false_eq_true,ite_false]

def pick {α : Type} (h : ROM.Params) (hist : History Port ROM.State α) (n : ℕ) (old : Mark) : Mark :=
  match hist.2[n]? with
  | none => old
  | some fr => if fresh h fr.1.1 fr.1.2.1 then some (fr.1.1.2,fr.2) else old

noncomputable def tagged (h : ROM.Params) (verifier : Word → PMF Word) (q : Port) (s : St) :=
  match q.2.reverse with
  | _ :: sel :: bits => reply h verifier sel (q.1,bits.reverse) s
  | _ => PMF.pure ([],s)

theorem at_tag {j : ℕ} (h : ROM.Params) (verifier : Word → PMF Word) (r : Fin (j+2)) (q : Port) (s : St) :
    tagged h verifier (q.1,q.2++FSPhaseDispatch.tag r) s=reply h verifier (decide (r.val=1)) q s := by
  simp [tagged,FSPhaseDispatch.tag]

theorem trace {α : Type} (h : ROM.Params) (j : ℕ) (P : Split.Prog Port Word α)
    (r : Fin (j+2)) (s : St) :
    (ProbOracleComp.runWith (FSPhaseDispatch.host j 0 (tagged h (fun _ => uniformWord h.outLen))) P (r,s)).map
      (fun v => (v.1,v.2.2)) =
    (walk (O h) P s.1).map (fun v => (v.1.1,v.1.2,if r.val=0 then s.2 else pick h v (r.val-1) s.2)) := by
  induction P using PFunctor.FreeM.recOn generalizing r s with
  | pure x => simp [walk,pick]
  | liftBind op k ih =>
    cases op with
    | inl n => simp only [Split.runWith_liftBind_inl,walk,PMF.map_bind,ih]
    | inr q =>
      obtain ⟨o,a⟩ := q;obtain rfl : o=0 := Subsingleton.elim ..
      simp only [Split.runWith_liftBind_inr,walk,PMF.map_bind,FSPhaseDispatch.host,at_tag,uniform,
        PMF.bind_map,PMF.map_comp,Function.comp_def,FSPhaseDispatch.next,ite_true]
      rw [at_tag h _ r (0,a) s,uniform,PMF.bind_map]
      apply congrArg (PMF.bind _);funext v
      simp only [Function.comp_apply,remember]
      rw [ih]
      apply congrArg (PMF.map · _);funext hist
      by_cases z : r.val=0
      · simp [FSMarkedTape.down,z,remember]
      · by_cases one : r.val=1
        · simp [FSMarkedTape.down,one,remember,pick]
        · have lt : 1<r.val := by omega
          have suc : r.val-1=(r.val-1-1)+1 := by omega
          have idx {β} (x : β) (xs : List β) : (x::xs)[r.val-1]?=xs[r.val-1-1]? := by
            conv_lhs => rw [suc]
            exact List.getElem?_cons_succ
          simp [FSMarkedTape.down,z,one,remember,pick,show r.val-1≠0 by omega]
          rw [idx]
end Foundations.FSSoundDispatch
