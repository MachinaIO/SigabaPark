import Definitions.Def_Foundations_BonehFranklinStoppedPaths

/-! # Honest replies on both sides of a ROM abort
The completed simulator services marked extraction and ordinary encryption
with the reference secret, retains the same shared ROM, and keeps servicing
all ports after failure. Erasing stopped runs gives exactly the original
master-free simulator on all surviving adaptive outputs.
-/
namespace Foundations.BonehFranklin.CompletedPorts
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
abbrev S (P : CP) := Fin P.val.q

noncomputable def reply (P : CP) (p : IBE.Params) (d : Ticket) (idx : ℕ) (b : Bool)
    (key : Option (S P) → Word) (enc : Option (S P) → Word → PMF Word)
    (q : Fin 3 × Word) (s : IndexedSimulator.State P) : PMF (Word × IndexedSimulator.State P) :=
  if q.1=2 then
    let st := record P true q.2 s
    if IBE.IsId p q.2 then (get P idx q.2 st).map fun z => (point P d z.1,z.2)
    else PMF.pure ([],st)
  else if q.1=0 then
    if IBE.IsId p q.2 ∧ q.2∉s.native.targets then
      (get P idx q.2 (record P false q.2 s)).map fun z =>
        (key z.1,{z.2 with native:={s.native with keyed:=s.native.keyed++[q.2]},stopped:=s.stopped || z.1.isNone})
    else PMF.pure ([],s)
  else match IBE.parsePrivate q.2 with
    | some (i,m,j,n) =>
      if s.native.challenged=false ∧ IBE.IsId p i ∧ IBE.IsId p j ∧ IBE.IsMsg p m ∧
        IBE.IsMsg p n ∧ m.length=n.length ∧ i∉s.native.keyed ∧ j∉s.native.keyed then
        let selected := if b then j else i
        (get P idx selected (record P false selected s)).bind fun z =>
          (enc z.1 (if b then n else m)).map fun ct =>
            (ct,{z.2 with native:={s.native with challenged:=true,targets:=[i,j]},stopped:=s.stopped || z.1.isSome})
      else PMF.pure ([],s)
    | none => PMF.pure ([],s)

def see {P : CP} {α : Type} (z : α × IndexedSimulator.State P) :=
  if z.2.stopped then none else some z

theorem unchanged (P : CP) (idx : ℕ) (i : Word) (s : IndexedSimulator.State P)
    (z : Option (S P) × IndexedSimulator.State P) (h : z∈(get P idx i s).support) :
    z.2.stopped=s.stopped := by
  unfold IndexedSimulator.get at h
  split at h
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp h;rfl
  · split at h
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp h;rfl
    · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h;rfl

private theorem constant {α β : Type} (D : PMF α) (v : β) : D.map (fun _ => v)=PMF.pure v := PMF.map_const ..

theorem step (P : CP) (p : IBE.Params) (d : Ticket) (idx : ℕ) (b : Bool)
    (key : Option (S P) → Word) (enc : Option (S P) → Word → PMF Word)
    (q : Fin 3 × Word) (s : IndexedSimulator.State P) :
    (reply P p d idx b key enc q s).map see =
      (dispatch P p d (fun r => key (some r)) (enc none) idx b q s).map see := by
  have record_flag (pub : Bool) (i : Word) : (record P pub i s).stopped=s.stopped := by cases pub <;> rfl
  by_cases pub : q.1=2
  · by_cases ok : IBE.IsId p q.2
    · cases hs : s.stopped with
      | false => simp [reply,dispatch,pub,ok,hs]
      | true =>
        simp only [reply,dispatch,pub,ok,hs,ite_true,PMF.map_comp,PMF.pure_map,see]
        rw [PMF.map]
        rw [←PMF.bind_const (IndexedSimulator.get P idx q.2 (record P true q.2 s)) (PMF.pure none)]
        apply RSATDF.MachAssembly.bind_congr_support
        intro z hz
        simp [see,Function.comp_def,unchanged P idx q.2 _ z hz,record_flag,hs]
    · cases hs : s.stopped <;> simp [reply,dispatch,pub,ok,hs,see,record_flag]
  by_cases ky : q.1=0
  · by_cases ok : IBE.IsId p q.2 ∧ q.2∉s.native.targets
    · simp only [reply,dispatch,ite_eq_right pub,ite_eq_left ky,ite_eq_left ok]
      cases hs : s.stopped with
      | false =>
        simp only [hs,Bool.false_eq_true,ite_false,PMF.map_comp]
        rw [PMF.map,PMF.map]
        apply RSATDF.MachAssembly.bind_congr_support
        intro z hz
        have h := (unchanged P idx q.2 _ z hz).trans ((record_flag false q.2).trans hs)
        rcases z with ⟨_|v,st⟩ <;> simp_all [see,Function.comp_def]
      | true =>
        simp [hs,see,PMF.map_comp,Function.comp_def,constant]
    · cases hs : s.stopped <;> simp [reply,dispatch,pub,ky,ok,hs,see]
  simp only [reply,dispatch,ite_eq_right pub,ite_eq_right ky]
  cases parse : IBE.parsePrivate q.2 with
  | none => cases hs : s.stopped <;> simp [hs]
  | some z =>
    rcases z with ⟨i,m,j,n⟩
    dsimp only
    by_cases ok : s.native.challenged=false ∧ IBE.IsId p i ∧ IBE.IsId p j ∧ IBE.IsMsg p m ∧
        IBE.IsMsg p n ∧ m.length=n.length ∧ i∉s.native.keyed ∧ j∉s.native.keyed
    · simp only [ite_eq_left ok,PMF.map_bind,PMF.map_comp]
      cases hs : s.stopped with
      | false =>
        simp only [hs,Bool.false_eq_true,ite_false,PMF.map_bind]
        apply RSATDF.MachAssembly.bind_congr_support
        intro z hz
        have h := (unchanged P idx _ _ z hz).trans ((record_flag false _).trans hs)
        rcases z with ⟨_|v,st⟩ <;> simp_all [see,Function.comp_def,PMF.map_comp,constant]
      | true =>
        simp [hs,see,Function.comp_def,constant]
    · cases hs : s.stopped <;> simp [ok,hs]
private theorem mass {α : Type} {P : CP} (D : PMF (α × IndexedSimulator.State P))
    (z : α × IndexedSimulator.State P) (live : z.2.stopped=false) :
    D.map see (some z)=D z := by
  classical
  rw [PMF.map_apply]
  have test (t : α × IndexedSimulator.State P) : some z=see t ↔ z=t := by
    by_cases bad : t.2.stopped=true
    · simp only [see,bad,ite_true,reduceCtorEq,false_iff]
      rintro rfl;simp [live] at bad
    · simp [see,bad]
  simp only [test,tsum_ite_eq']

theorem adaptive (P : CP) (p : IBE.Params) (d : Ticket) (idx : ℕ) (b : Bool)
    (key : Option (S P) → Word) (enc : Option (S P) → Word → PMF Word)
    (A : Machine 3) (input : Word) (z : Word × IndexedSimulator.State P) (live : z.2.stopped=false) :
    A.runWith (reply P p d idx b key enc) input {} z =
      A.runWith (dispatch P p d (fun r => key (some r)) (enc none) idx b) input {} z := by
  let o := dispatch P p d (fun r => key (some r)) (enc none) idx b
  let f := reply P p d idx b key enc
  have single (q s) (r : Word × IndexedSimulator.State P) (h : r.2.stopped=false) :
      f q s r=o q s r := by
    rw [←mass (f q s) r h,←mass (o q s) r h]
    exact congrArg (fun D => D (some r)) (step P p d idx b key enc q s)
  have fail (q s) (bad : s.stopped=true) (r : Word × IndexedSimulator.State P) (h : r.2.stopped=false) :
      o q s r=0 := by
    have ne : r≠([],s) := fun eq => by rw [eq] at h;simp [bad] at h
    simp [o,dispatch,bad,PMF.pure_apply,ne,Ne.symm ne]
  have gone (hnd : StoppedPaths.Handler P) (no : ∀ q s, s.stopped=true →
      ∀ r : Word × IndexedSimulator.State P, r.2.stopped=false → hnd q s r=0)
      (prog : ProbOracleComp (fun _ : Fin 3 × Word => Word) Word) (s : IndexedSimulator.State P)
      (bad : s.stopped=true) : ProbOracleComp.runWith hnd prog s z=0 := by
    apply (PMF.apply_eq_zero_iff ..).mpr
    intro hz
    have keep (q t) (ht : t.stopped=true) (w u) (hm : (w,u)∈(hnd q t).support) : u.stopped=true := by
      cases hu : u.stopped
      · exact False.elim (hm (no q t ht (w,u) hu))
      · rfl
    have endBad := ProbOracleComp.runWith_invariant hnd _ keep prog s bad z.1 z.2 hz
    simp [live] at endBad
  have nof (q s) (bad : s.stopped=true) (r : Word × IndexedSimulator.State P) (h : r.2.stopped=false) :
      f q s r=0 := (single q s r h).trans (fail q s bad r h)
  have run (prog : ProbOracleComp (fun _ : Fin 3 × Word => Word) Word) (s : IndexedSimulator.State P) :
      ProbOracleComp.runWith f prog s z=ProbOracleComp.runWith o prog s z := by
    induction prog using ProbOracleComp.induction generalizing s with
    | pure => rfl
    | sample_bind n k ih =>
      simp only [ProbOracleComp.runWith_sample_bind,PMF.bind_apply]
      exact tsum_congr fun i => congrArg _ (ih i s)
    | query_bind q k ih =>
      simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.bind_apply]
      apply tsum_congr;intro r
      cases he : r.2.stopped with
      | false => rw [single q s r he,ih]
      | true => rw [gone f nof _ _ he,gone o fail _ _ he,mul_zero,mul_zero]
  exact run (A.machine.runOracle A.time input) {}

end Foundations.BonehFranklin.CompletedPorts
