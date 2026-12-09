import Definitions.Def_Foundations_CramerShoup_RouteSemantics

/-!
# Reading frames from arbitrary ciphertexts

The bounded scanner returns candidate data and a residual word even when the
input is malformed. On a complete frame it returns precisely the payload and
suffix. The decryption pipeline can therefore validate its candidate by
re-encoding the accepted ciphertext.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open ElGamalM

def scan : ℕ → List Bool → List Bool × List Bool
  | 0, w => ([],w)
  | n+1, true :: b :: r => let p := scan n r; (b::p.1,p.2)
  | _+1, false :: r => ([],r)
  | _+1, _ => ([],[])

theorem scan_nil (n : ℕ) : scan n [] = ([],[]) := by cases n <;> rfl

theorem scan_length (n : ℕ) (w : List Bool) :
    (scan n w).1.length ≤ w.length ∧ (scan n w).2.length ≤ w.length := by
  induction n generalizing w with
  | zero => simp [scan]
  | succ n ih =>
    cases w with
    | nil => simp [scan]
    | cons b tail =>
      cases b with
      | false => simp [scan]
      | true =>
        cases tail with
        | nil => simp [scan]
        | cons c r =>
          have := ih r
          simp [scan]; omega

theorem scan_frame (v r : List Bool) (n : ℕ) (h : v.length < n) :
    scan n (MultiTapeTM.frame v ++ r) = (v,r) := by
  induction v generalizing n with
  | nil => cases n <;> simp_all [scan, NumberKit.frame_eq, NumberKit.frameBody]
  | cons b v ih =>
    cases n with
    | zero => omega
    | succ n =>
      change (b :: (scan n (MultiTapeTM.frame v ++ r)).1, (scan n (MultiTapeTM.frame v ++ r)).2) = _
      rw [ih _ (by simp at h; omega)]

theorem run_scan {o i d : Fin 42} (hoi : o ≠ i) (hod : o ≠ d) (hid : i ≠ d)
    (n : ℕ) (s : Store 42) (hd : s d = []) :
    run (rdN o i d n) s =
      Function.update (Function.update s o (s o ++ (scan n (s i)).1)) i (scan n (s i)).2 := by
  induction n generalizing s with
  | zero =>
    simp only [rdN, rdLoop, run_seq, run_nop, run_prim, Prim.apply, scan, List.append_nil]
    funext j
    by_cases h : j = d <;> by_cases h' : j = i <;> by_cases h'' : j = o <;> subst_vars <;> simp_all
  | succ n ih =>
    have next : run (rdN o i d (n+1)) s = run (rdN o i d n) (run (rdStep o i d) s) := rfl
    rw [next]
    rcases hw : s i with _ | ⟨b,tail⟩
    · have st : run (rdStep o i d) s = Function.update (Function.update s i []) d [true] := by
        simp [rdStep, run_ifBlank, run_ifBit, hd, hw, run_seq, run_prim, Prim.apply, hid.symm]
      rw [st, rdN, run_seq, run_rdLoop_done _ _ (by simp), run_prim]
      funext j
      by_cases h : j = d <;> by_cases h' : j = i <;> by_cases h'' : j = o <;> subst_vars <;>
        simp_all [Prim.apply, scan, Function.update_apply]
    · cases b with
      | false =>
        have st : run (rdStep o i d) s = Function.update (Function.update s i tail) d [true] := by
          simp [rdStep, run_ifBlank, run_ifBit, hd, hw, run_seq, run_prim, Prim.apply, hid.symm]
        rw [st, rdN, run_seq, run_rdLoop_done _ _ (by simp), run_prim]
        funext j
        by_cases h : j = d <;> by_cases h' : j = i <;> by_cases h'' : j = o <;> subst_vars <;>
          simp_all [Prim.apply, scan, Function.update_apply]
      | true =>
        have st : run (rdStep o i d) s =
            Function.update (Function.update (Function.update s i tail) o (s o ++ tail.take 1)) i tail.tail := by
          simp [rdStep, run_ifBlank, run_ifBit, hd, hw, run_seq, run_prim, Prim.apply, hoi, hoi.symm]
        rw [st, ih _ (by simp [hid.symm,hod.symm,hd])]
        funext j
        cases tail <;> by_cases h : j = i <;> by_cases h' : j = o <;> subst_vars <;>
          simp_all [scan, scan_nil, Function.update_apply, List.append_assoc]

namespace Move
variable {n : ℕ}
def softRead (o i : Fin 42) (hoi : o ≠ i) (ho : o ≠ 41) (hi : i ≠ 41) : Move n where
  block := Route.read o i
  act s := Function.update (Function.update s o (s o ++ (scan n (s i)).1)) i (scan n (s i)).2
  ready s := s 41 = []
  law s h := run_scan hoi ho hi n s h

def takeWord (o i : Fin 42) (hoi : o ≠ i) (k : ℕ) (hk : k ≤ n) : Move n where
  block := ⟨NumberKit.moveN o i k, ElG.lf_moveN _ _ _, NumberKit.coinFree_moveN _ _ _, 2,
    by rw [ElG.pcount_moveN]; omega⟩
  act s := Function.update (Function.update s o (s o ++ (s i).take k)) i ((s i).drop k)
  ready _ := True
  law s _ := NumberKit.run_moveN hoi k s

end Move
end Foundations.CSM
