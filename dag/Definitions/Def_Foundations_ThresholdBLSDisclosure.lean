import Definitions.Def_Foundations_ThresholdBLSSource
import Definitions.Def_Foundations_GlueP_Bounded

/-! A bounded tape discloses exactly the selected fixed-width scalar words and emits
an empty frame at every unselected position. -/
namespace Foundations.ThresholdBLSDisclosure
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib ElGamalM
abbrev W := List Bool

def one (w : ℕ) : Prog 9 := .prim (.pop 3 2) ⨾ NumberKit.moveN 4 0 w ⨾
  .ifBit 2 (frmN 1 4 w) (.prim (.clear 4) ⨾ .prim (.snoc 1 false))

def scan (w : ℕ) : ℕ → Prog 9
  | 0 => nop 1
  | n+1 => one w ⨾ scan w n

def program (n w : ℕ) := NumberKit.moveN (3 : Fin 9) 0 n ⨾ scan w n
noncomputable def machine (n w : ℕ) := (program n w).toMachine 0 1 (n+n*w)

def mask (rows : List (Bool × W)) := rows.map Prod.fst
def data (rows : List (Bool × W)) := (rows.map Prod.snd).flatten
def disclosed (rows : List (Bool × W)) := encodeTuple (rows.map fun (b,x) => if b then x else [])

theorem scan_run (w : ℕ) (rows : List (Bool × W)) (hw : ∀ r∈rows,r.2.length=w)
    (s : Store 9) (h0 : s 0=data rows) (h3 : s 3=mask rows) (h4 : s 4=[]) :
    run (scan w rows.length) s 1 = s 1 ++ disclosed rows := by
  induction rows generalizing s with
  | nil => simp [scan,disclosed,encodeTuple_nil]
  | cons r rs ih =>
    rcases r with ⟨b,x⟩
    have hx := hw (b,x) (.head _)
    change x.length=w at hx
    have e0 : s 0=x++data rs := h0
    have e3 : s 3=b::mask rs := h3
    let t := run (one w) s
    have move := NumberKit.run_moveN (o:=4) (x:=0) (by decide : (4:Fin 9)≠0)
    have h : t 0=data rs ∧ t 3=mask rs ∧ t 4=[] ∧ t 1=s 1++MultiTapeTM.frame (if b then x else []) := by
      cases b <;> simp [t,one,run_seq,run_prim,Prim.apply,move,run_ifBit,hd,e3,e0,h4,←hx,
        run_frmN (by decide : (1:Fin 9)≠4),MultiTapeTM.frame]
    change run (scan w rs.length) t 1=_
    rw [ih (fun _ hr => hw _ (.tail _ hr)) t h.1 h.2.1 h.2.2.1,h.2.2.2]
    simp [disclosed,encodeTuple_cons,List.append_assoc]

theorem flags (n w : ℕ) : (program n w).WF ∧ (program n w).CoinFree := by
  have cf := NumberKit.coinFree_moveN (4:Fin 9) 0 w
  have fr := cf_frmN (1:Fin 9) 4 w
  have c : (one w).CoinFree := by simpa [one,CoinFree,coinFreeB] using And.intro cf fr
  have wf : (one w).WF := ⟨trivial,NumberKit.wf_moveN ..,wf_of_lf _ (lf_frmN ..),trivial,trivial⟩
  have sc : ∀ n,(scan w n).WF ∧ (scan w n).CoinFree := by
    intro k
    induction k with
    | zero => exact ⟨trivial,rfl⟩
    | succ k ih => exact ⟨⟨wf,ih.1⟩,by simpa only [scan,CoinFree,coinFreeB,Bool.and_eq_true] using And.intro c ih.2⟩
  exact ⟨⟨NumberKit.wf_moveN ..,(sc n).1⟩,by simpa only [program,CoinFree,coinFreeB,Bool.and_eq_true] using And.intro (NumberKit.coinFree_moveN (3:Fin 9) 0 (n)) (sc n).2⟩

theorem run (w : ℕ) (rows : List (Bool × W)) (hw : ∀ r∈rows,r.2.length=w) :
    (machine rows.length w).run (mask rows++data rows)=PMF.pure (disclosed rows) := by
  have ml : (mask rows).length=rows.length := by simp [mask]
  have dl : (data rows).length=rows.length*w := by
    induction rows with
    | nil => simp [data]
    | cons r rs ih =>
      change (r.2++data rs).length=(rs.length+1)*w
      rw [List.length_append,hw _ (.head _),ih (fun _ h => hw _ (.tail _ h)) (by simp [mask])]
      simp [Nat.add_mul,add_comm]
  rw [machine,run_toMachine _ (flags ..).1 _ _ _ _ (by simp [ml,dl]),law_eq_run_of_coinFree _ (flags ..).2,PMF.pure_map]
  apply congrArg PMF.pure
  simp only [program,run_seq,NumberKit.run_moveN (by decide : (3:Fin 9)≠0)]
  rw [scan_run w rows hw]
  all_goals simp [inputStore,←ml]

end Foundations.ThresholdBLSDisclosure
