import Definitions.Def_ClauseRichPreprocessing

open OpenProblems.HighSparkGapSVP_V2

namespace OpenProblems.HighSparkGapSVP_V2.ClauseFlags

private noncomputable def bit (q : ℕ) (P : Prop) : ZMod q := by
  classical exact if P then 1 else 0

private def fieldOr {q : ℕ} (x y : ZMod q) := x+y-x*y

private theorem bit_or (q : ℕ) (P Q : Prop) :
    fieldOr (bit q P) (bit q Q) = bit q (P ∨ Q) := by
  classical
  by_cases hp : P <;> by_cases hq : Q <;> simp [fieldOr,bit,hp,hq]

private theorem bit_and (q : ℕ) (P Q : Prop) :
    bit q P * bit q Q = bit q (P ∧ Q) := by
  classical
  by_cases hp : P <;> by_cases hq : Q <;> simp [bit,hp,hq]

private def slot {n c : ℕ} (j : Fin c) (l : Fin 3) (v : Fin n) (b : Bool) :
    Fin (c*3*n*2) := flatIdx (flatIdx (flatIdx j l) v) (if b then (1:Fin 2) else 0)

private theorem read_slot {n c q : ℕ} (φ : ThreeCNF n c) (j : Fin c) (l : Fin 3)
    (v : Fin n) (b : Bool) :
    encodeCNF φ (slot j l v b) = bit q (φ j l = (v,b)) := by
  classical
  have hn : 0 < n := Nat.zero_lt_of_lt v.isLt
  have hj : (j.val*3+l.val)/3=j.val := by omega
  cases b <;>
    simp [encodeCNF,bit,hj,slot,flatIdx,Nat.mul_add_div,Nat.mod_eq_of_lt v.isLt,
      Nat.mod_eq_of_lt l.isLt,Nat.div_eq_of_lt v.isLt,hn,j.isLt,l.isLt,
      Nat.mul_comm,Prod.ext_iff,Fin.ext_iff]

private abbrev Row (n : ℕ) := Fin 3 → Fin n × Bool

private def Preserves {I s t : ℕ} (w : SmallConstWires I s) (v : SmallConstWires I t) :=
  ∃ lift : Fin s → Fin t, ∀ {q : ℕ} (x : Fin I → ZMod q) i, evalWires v x (lift i) = evalWires w x i

private theorem readRow {n c s : ℕ} (w : SmallConstWires (c*3*n*2) s)
    (j : Fin c) (r : Row n) (prev : Fin s) :
    ∃ (u : SmallConstWires (c*3*n*2) (s+8)) (out : Fin (s+8)), Preserves w u ∧
      ∀ {q : ℕ} (φ : ThreeCNF n c),
        evalWires u (encodeCNF (q:=q) φ) out =
          fieldOr (evalWires w (encodeCNF φ) prev) (bit q (φ j = r)) := by
  let idx (l : Fin 3) := slot j l (r l).1 (r l).2
  let w1 := w.snoc (.input (idx 0))
  let w2 := w1.snoc (.input (idx 1))
  let w3 := w2.snoc (.mul (Fin.last s).castSucc (Fin.last (s+1)))
  let w4 := w3.snoc (.input (idx 2))
  let w5 := w4.snoc (.mul (Fin.last (s+2)).castSucc (Fin.last (s+3)))
  let old := prev.castSucc.castSucc.castSucc.castSucc.castSucc
  let w6 := w5.snoc (.mul old (Fin.last (s+4)))
  let w7 := w6.snoc (.add old.castSucc (Fin.last (s+4)).castSucc)
  let w8 := w7.snoc (.sub (Fin.last (s+6)) (Fin.last (s+5)).castSucc)
  refine ⟨w8, Fin.last (s+7), ⟨fun i => i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc, ?_⟩, ?_⟩
  · intros; simp [w8,w7,w6,w5,w4,w3,w2,w1,evalWires]
  · intro q φ
    have e : ((φ j 0 = r 0 ∧ φ j 1 = r 1) ∧ φ j 2 = r 2) ↔ φ j = r := by
      constructor
      · rintro ⟨⟨h0,h1⟩,h2⟩
        funext l; fin_cases l <;> assumption
      · intro h; simp [h]
    simp [w8,w7,w6,w5,w4,w3,w2,w1,old,evalWires,idx,read_slot,bit_and,fieldOr,e]

private theorem scan {n c s : ℕ} (w : SmallConstWires (c*3*n*2) s)
    (z : Fin s) (hz : ∀ {q : ℕ} (φ : ThreeCNF n c), evalWires w (encodeCNF (q:=q) φ) z = 0)
    (r : Row n) (k : ℕ) (js : Fin k → Fin c) :
    ∃ (t : ℕ) (u : SmallConstWires (c*3*n*2) t) (o : Fin t), t = s+8*k ∧ Preserves w u ∧
      ∀ {q : ℕ} (φ : ThreeCNF n c), evalWires u (encodeCNF (q:=q) φ) o =
        bit q (∃ i, φ (js i) = r) := by
  induction k with
  | zero => exact ⟨s,w,z,by omega,⟨id,by simp⟩,by intros; simp [hz,bit]⟩
  | succ k ih =>
    obtain ⟨t,v,o,ht,⟨lv,hv⟩,ho⟩ := ih (fun i => js i.castSucc)
    obtain ⟨u,b,⟨lu,hu⟩,hb⟩ := readRow v (js (Fin.last k)) r o
    refine ⟨t+8,u,b,by omega,⟨fun i => lu (lv i),by intros; simp [hu,hv]⟩,?_⟩
    intro q φ
    have eqv : ((∃ i : Fin k, φ (js i.castSucc) = r) ∨ φ (js (Fin.last k)) = r) ↔
        ∃ i, φ (js i) = r := by
      rw [Fin.exists_fin_succ']
    simp only [hb,ho,bit_or,eqv]

private theorem allRows {n c s : ℕ} (w : SmallConstWires (c*3*n*2) s)
    (z : Fin s) (hz : ∀ {q : ℕ} (φ : ThreeCNF n c), evalWires w (encodeCNF (q:=q) φ) z = 0)
    (k : ℕ) (rs : Fin k → Row n) :
    ∃ (t : ℕ) (u : SmallConstWires (c*3*n*2) t) (out : Fin k → Fin t), t = s+8*c*k ∧
      Preserves w u ∧ ∀ {q : ℕ} (φ : ThreeCNF n c) i, evalWires u (encodeCNF (q:=q) φ) (out i) =
        bit q (∃ j, φ j = rs i) := by
  induction k with
  | zero => exact ⟨s,w,Fin.elim0,by simp,⟨id,by simp⟩,by intro q φ i; exact Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨t,v,o,ht,⟨lv,hv⟩,ho⟩ := ih (fun i => rs i.castSucc)
    have hzero {q : ℕ} (φ : ThreeCNF n c) : evalWires v (encodeCNF (q:=q) φ) (lv z) = 0 := by rw [hv,hz]
    obtain ⟨t',v',b,ht',⟨lu,hu⟩,hb⟩ := scan v (lv z) hzero (rs (Fin.last k)) c id
    refine ⟨t',v',Fin.snoc (fun i => lu (o i)) b,by rw [ht',ht,Nat.mul_succ]; omega,
      ⟨fun i => lu (lv i),by intros; simp [hu,hv]⟩,?_⟩
    intro q φ i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hb,hu,ho]

end OpenProblems.HighSparkGapSVP_V2.ClauseFlags
open OpenProblems.HighSparkGapSVP_V2.ClauseFlags

theorem solution (n : ℕ) :
    ∃ (rows : Fin ((2*n)^3) ≃ (Fin 3 → Fin n × Bool)), ∀ c : ℕ,
      ∃ (C : SmallConstCircuit (c*3*n*2) ((2*n)^3) (1+8*c*(2*n)^3)),
      (∀ (q : ℕ) (φ : ThreeCNF n c) i,
        evalWires C.wires (encodeCNF (q:=q) φ) (C.outputs i) =
          if orderedClausePresent φ (rows i) then 1 else 0) ∧
      (∀ (φ : ThreeCNF n c) (a : Fin n → Bool), evalCNF φ a ↔
        ∀ i, evalSmallConstCircuit C (encodeCNF (q:=2) φ) i = 1 → ∃ l, a ((rows i l).1) = (rows i l).2) := by
  classical
  have card : Fintype.card (Fin 3 → Fin n × Bool) = (2*n)^3 := by simp [Nat.mul_comm]
  let rows := (Fintype.equivFinOfCardEq card).symm
  refine ⟨rows, ?_⟩
  intro c
  let init : SmallConstWires (c*3*n*2) 1 := .snoc .empty .const0
  have hz {q : ℕ} (φ : ThreeCNF n c) : evalWires init (encodeCNF (q:=q) φ) (Fin.last 0) = 0 := by
    simp only [init,evalWires,Fin.snoc_last]
  obtain ⟨s,w,o,hs,_,ho⟩ := allRows init (Fin.last 0) hz _ rows
  subst s
  refine ⟨⟨w,o⟩,?_,?_⟩
  · intro q φ i
    by_cases h : ∃ j, φ j = rows i <;> simpa [bit,orderedClausePresent,h] using (ho (q:=q) φ i)
  · intro φ a
    constructor
    · intro h i hflag
      have hp : ∃ j, φ j = rows i := by
        by_contra hn
        simp [evalSmallConstCircuit,ho,bit,hn] at hflag
      obtain ⟨j,hj⟩ := hp
      rw [← hj]
      exact h j
    · intro h j
      obtain ⟨i,hi⟩ := rows.surjective (φ j)
      have hp : ∃ j, φ j = rows i := ⟨j,hi.symm⟩
      have hv : evalWires w (encodeCNF (q:=2) φ) (o i) = 1 := by rw [ho]; simp [bit,hp]
      simpa [hi] using h i hv
