import Definitions.Def_Foundations_VerificationReplay

/-! # Selecting a verification request in a signing-only game (Theorem 6.1)
The selector stops before the chosen call. Thus its output is checked against
exactly the signing history that existed when the verification was requested. -/
namespace Foundations.VerificationSelector
open SigabaNeo Cslib VerificationReplay
abbrev One := ProbOracleComp (fun _ : Fin 1 × W => W) W

noncomputable def fresh (p : MAC.Params) (w : W) (s : Signed) : Bool :=
  match decodeArgs 2 w with
  | some [m,t] => decide (MAC.IsMsg p m ∧ (m,t) ∉ s)
  | _ => false

noncomputable def selectQuery (p : MAC.Params) : Pgm → Signed → ℕ → One
  | .pure _,_,_ => .pure []
  | .liftBind (.inl n) c,s,i => .liftBind (.inl n) fun z => selectQuery p (c z) s i
  | .liftBind (.inr q) c,s,i => match i with
    | 0 => .pure (if q.1 = MAC.signOp then [] else q.2)
    | i+1 => if q.1 = MAC.signOp then
        if MAC.IsMsg p q.2 then .liftBind (.inr (0,q.2)) fun t => selectQuery p (c t) (s++[(q.2,t)]) i
        else selectQuery p (c []) s i
      else selectQuery p (c (if fresh p q.2 s then encBit false else [])) s i

noncomputable def test (p : MAC.Params) (I : Impl MAC.sig) (k : W) (a : Pgm) (s : Signed) (i : ℕ) :=
  (ProbOracleComp.runWith (MAC.signOracle p I k) (selectQuery p a s i) s).bind fun z =>
    MAC.forgeryWins p I k z.2 z.1

def deny (z : W × Signed × Bool) : W := if z.2.2 then encBit false else z.1

theorem delay (p : MAC.Params) (I : Impl MAC.sig) (k : W) (q : Q) (c : W → Pgm) (s : Signed) (i : ℕ) :
    test p I k (.liftBind (.inr q) c) s (i+1) = (step p I k q s).bind fun z =>
      test p I k (c (deny z)) z.2.1 i := by
  unfold step MAC.vqOracle
  by_cases hs : q.1=MAC.signOp
  · by_cases hm : MAC.IsMsg p q.2
    · simp only [hs,hm,ite_true,PMF.bind_map,Function.comp_def,deny,Bool.false_eq_true,ite_false]
      unfold test
      rw [selectQuery]
      simp only [hs,hm,ite_true]
      change (((MAC.signOracle p I k (0,q.2) s).bind _).bind _) = _
      simp only [MAC.signOracle,hm,ite_true,PMF.bind_map,PMF.bind_bind,Function.comp_def]
      rfl
    · simp [test,selectQuery,hs,hm,deny]
  · simp only [hs,ite_false]
    cases he : decodeArgs 2 q.2 with
    | none => simp [test,selectQuery,hs,fresh,he,deny]
    | some xs =>
      rcases xs with _|⟨m,_|⟨t,_|rest⟩⟩ <;> try simp [test,selectQuery,hs,fresh,he,deny]
      by_cases hm : MAC.IsMsg p m ∧ (m,t) ∉ s
      · simp [test,selectQuery,hs,fresh,he,hm,PMF.bind_map,Function.comp_def,deny]
        apply Eq.symm
        convert PMF.bind_const (MAC.accepts p I k m t) _ using 2
        funext b
        cases b <;> rfl
      · simp [test,selectQuery,hs,fresh,he,hm,deny]

theorem immediate (p : MAC.Params) (I : Impl MAC.sig) (k : W) (q : Q) (c : W → Pgm) (s : Signed) :
    ((step p I k q s).map (fun z => z.2.2)) true ≤ (test p I k (.liftBind (.inr q) c) s 0) true := by
  unfold step test selectQuery MAC.vqOracle
  change _ ≤ ((PMF.pure (_ ,s)).bind _) true
  rw [PMF.pure_bind]
  by_cases hs : q.1=MAC.signOp
  · split <;> split <;> simp_all [PMF.map_comp,Function.comp_def,←PMF.bind_pure_comp]
  · simp only [hs,ite_false]
    unfold MAC.forgeryWins
    cases he : decodeArgs 2 q.2 with
    | none => simp
    | some xs =>
      rcases xs with _|⟨m,_|⟨t,_|rest⟩⟩ <;> try exact (by change ((PMF.pure _).map _) true ≤ (PMF.pure false) true; simp)
      dsimp only
      split
      · rw [PMF.map_comp]
        change ((MAC.accepts p I k m t).map id) true ≤ _
        rw [PMF.map_id]
      · simp

end Foundations.VerificationSelector
