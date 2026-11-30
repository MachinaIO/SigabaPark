import Definitions.Def_Foundations_MerkleTree_DecodeBranch

/-! # Bounded Merkle collision decoder
The recognizer has one branch for each position, independently of the number of
possible digests, items, and authentication paths. On malformed words it writes
the fixed dummy interpreter state.
-/
namespace Foundations.MerkleTree.MTP
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MTQ MTL MTS GlueP GGMHM

def dummy (q : Params) : List Bool := encodeTuple [
  encodeTuple (Qof (0,dItem q,dItem q,dSibs q,dSibs q)),[],sched q 0,[false]]

theorem tab_bad (q : Params) (w : List Bool) (h : pData q w = none) : tab1 q w = dummy q := by
  simp [tab1,qd,h,dummy,opsOf,sched]

theorem len_dummy (q : Params) : (dummy q).length ≤ tabB q := by
  have h : pData q [] = none := by
    cases e : pData q [] with
    | none => rfl
    | some p =>
      obtain ⟨j,hj,hw⟩ := pData_has_match q [] e
      obtain ⟨y,x,v,ss,tt,_,he⟩ := (match_iff ..).1 hw
      have he' := congrArg List.length he
      simp [raw,encodeTuple_cons,Prog.length_frame] at he'; omega
  rw [← tab_bad q [] h]; exact length_tab1_le q []

def branches (q : Params) : ℕ → Prog 42
  | 0 => putW 41 (dummy q)
  | j+1 => Pattern.probe (outPat q j) ⨾ .ifBlank 22 (branches q j)
      (.prim (.clear 22) ⨾ goodBranch q j)

theorem lf_branches (q : Params) (n : ℕ) : (branches q n).LoopFree := by
  induction n with
  | zero => exact loopFree_putW ..
  | succ n ih => exact ⟨⟨trivial,Pattern.lf_test _,trivial⟩,ih,trivial,lf_parseP _ (lf_asm ..) _⟩
theorem cf_branches (q : Params) (n : ℕ) : (branches q n).CoinFree := by
  induction n with
  | zero => exact coinFree_putW ..
  | succ n ih =>
    have h := Pattern.cf_test (outPat q n); have hb := cf_good q n
    simp only [Prog.CoinFree] at *; simp [branches,Pattern.probe,Prog.coinFreeB, *]

theorem run_branches (q : Params) (w : List Bool) (h : w.length ≤ outBound q)
    (N : ℕ) (hN : N ≤ 2^q.depth)
    (complete : pData q w = none ∨ ∃ j < N, Pattern.fits (outPat q j) w = true) :
    run (branches q N) (inputStore 0 w) 41 = tab1 q w := by
  induction N with
  | zero =>
    have hh : pData q w = none := by rcases complete with h|⟨_,hj,_⟩; exact h; omega
    simp [branches,run_putW,tab_bad q w hh]
  | succ j ih =>
    rw [branches,run_seq,Pattern.run_probe _ _ (by simp [inputStore]) (by simp [inputStore]),run_ifBlank]
    have e0 : inputStore (0 : Fin 42) w 0 = w := by simp [inputStore]
    rw [e0]
    have e : Function.update (inputStore (0 : Fin 42) w) 22 [] = inputStore 0 w := by
      apply Function.update_eq_self_iff.mpr; simp [inputStore]
    by_cases hh : Pattern.fits (outPat q j) w = true
    · simp [hh,run_seq,run_prim,Prim.apply,Function.update_idem,e,run_good q j (by omega) w hh h]
    · rw [if_neg hh,e,if_pos (by simp [inputStore])]
      apply ih (by omega)
      rcases complete with hc|⟨i,hi,him⟩
      · exact Or.inl hc
      · have ne : i ≠ j := fun e => hh (e ▸ him)
        exact Or.inr ⟨i,by omega,him⟩

theorem pc_branches (q : Params) (N : ℕ) (h : N ≤ 2^q.depth) :
    (branches q N).pcount ≤ tabB q+1+N*(5*outBound q+100*(cap q+1)+2*nOps q+60) := by
  induction N with
  | zero => simpa [branches,pcount_putW] using Nat.add_le_add_right (len_dummy q) 1
  | succ j ih =>
    have h1 := Pattern.pc_test (outPat q j)
    have h2 := len_outPat q j (by omega)
    have h3 := ih (by omega); have h4 := pc_good q j
    rw [Nat.succ_mul j]; simp only [branches,Pattern.probe,pcount]; omega

noncomputable def dec1MP (q : Params) := GGMHM.pM (branches q (2^q.depth)) (outBound q)

theorem run_dec1MP (q : Params) (w : List Bool) (h : w.length ≤ outBound q) :
    (dec1MP q).run w = PMF.pure (tab1 q w) := by
  rw [dec1MP,GGMHM.run_pM _ (lf_branches ..) (cf_branches ..) _ _ h,run_branches q w h _ le_rfl]
  cases e : pData q w with
  | none => exact Or.inl rfl
  | some p => exact Or.inr (pData_has_match q w e)

theorem det_dec1MP (q : Params) : (dec1MP q).Deterministic :=
  Kit.deterministic_machineC (.prog (branches q (2^q.depth))) (cf_branches q (2^q.depth)) _ _ _

theorem cost_dec1MP (q : Params) :
    (dec1MP q).cost ≤ KM*(outBound q + (tabB q+1+2^q.depth*
      (5*outBound q+100*(cap q+1)+2*nOps q+60))+1)^2 := by
  apply (cost_pM_le _ (lf_branches ..) _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  exact Nat.add_le_add_right (Nat.add_le_add_left (pc_branches q _ le_rfl) _) _

end Foundations.MerkleTree.MTP
