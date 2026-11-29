import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

namespace OpenProblems.HighSparkGapSVP_V2.PrefixTree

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

private def Preserves {I q s t : ℕ} (w : SmallConstWires I s) (v : SmallConstWires I t) :=
  ∃ lift : Fin s → Fin t, ∀ (x : Fin I → ZMod q) i, evalWires v x (lift i) = evalWires w x i

private theorem disjunction {I q s : ℕ} (w : SmallConstWires I s) (i j : Fin s) :
    ∃ (t : ℕ) (v : SmallConstWires I t) (o : Fin t), t=s+3 ∧ Preserves (q:=q) w v ∧
      ∀ x : Fin I → ZMod q, evalWires v x o = fieldOr (evalWires w x i) (evalWires w x j) := by
  let u := w.snoc (.mul i j)
  let a := u.snoc (.add i.castSucc j.castSucc)
  let v := a.snoc (.sub (Fin.last (s+1)) (Fin.last s).castSucc)
  exact ⟨s+3,v,Fin.last (s+2),rfl,⟨fun k => k.castSucc.castSucc.castSucc, by intros; simp [u,a,v,evalWires]⟩,
    by intros; simp [u,a,v,evalWires,fieldOr]⟩

/-- Extend every old accumulator by one input indicator. -/
private theorem accumulate {I q s : ℕ} (w : SmallConstWires I s) (p : ℕ)
    (old : Fin p → Fin s) (input : Fin p → Fin I) :
    ∃ (t : ℕ) (v : SmallConstWires I t) (o : Fin p → Fin t), t=s+2*p ∧
      Preserves (q:=q) w v ∧ ∀ (x : Fin I → ZMod q) i,
        evalWires v x (o i) = evalWires w x (old i) + x (input i) := by
  induction p with
  | zero => exact ⟨s,w,Fin.elim0,by simp,⟨id,by simp⟩,fun _ i => Fin.elim0 i⟩
  | succ p ih =>
    obtain ⟨t,v,o,ht,⟨lift,hl⟩,ho⟩ := ih (fun i => old i.castSucc) (fun i => input i.castSucc)
    let j := Fin.last p
    let u := v.snoc (.input (input j))
    let v' := u.snoc (.add (lift (old j)).castSucc (Fin.last t))
    refine ⟨t+2,v',Fin.snoc (fun i => (o i).castSucc.castSucc) (Fin.last (t+1)),by omega,
      ⟨fun i => (lift i).castSucc.castSucc,by intros; simp [v',u,evalWires,hl]⟩,?_⟩
    intro x k
    refine Fin.lastCases ?_ (fun i => ?_) k <;> simp [j,v',u,evalWires,hl,ho]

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

/-- The first r variables remain unassigned. -/
private def reached {n c : ℕ} (r : ℕ) (a : Fin n → Bool) (φ : ThreeCNF n c)
    (j : Fin c) (l : Fin 3) :=
  r ≤ (φ j l).1.val ∧ a (φ j l).1 = (φ j l).2

private def extendible {n c : ℕ} (r : ℕ) (a : Fin n → Bool) (φ : ThreeCNF n c) :=
  ∃ b : Fin n → Bool, (∀ i, r ≤ i.val → b i = a i) ∧ evalCNF φ b

private theorem extendible_zero {n c : ℕ} (a : Fin n → Bool) (φ : ThreeCNF n c) :
    extendible 0 a φ ↔ ∀ j, ∃ l, reached 0 a φ j l := by
  constructor
  · rintro ⟨b,hb,he⟩
    have h : b = a := funext fun i => hb i (by omega)
    simpa [reached,h,evalCNF] using he
  · intro h; exact ⟨a, by simp, by simpa [evalCNF,reached] using h⟩

private theorem extendible_succ {n c r : ℕ} (hr : r < n) (a : Fin n → Bool) (φ : ThreeCNF n c) :
    extendible (r+1) a φ ↔
      extendible r (Function.update a ⟨r,hr⟩ false) φ ∨
      extendible r (Function.update a ⟨r,hr⟩ true) φ := by
  classical
  let v : Fin n := ⟨r,hr⟩
  constructor
  · rintro ⟨b,hs,he⟩
    have h : extendible r (Function.update a v (b v)) φ := by
      refine ⟨b,?_,he⟩
      intro i hi
      by_cases h : i=v
      · simp [h]
      · have hn : i.val ≠ r := fun hr => h (Fin.ext hr)
        simpa [Function.update_of_ne h] using hs i (by omega)
    cases hbit : b v <;> simp [hbit] at h <;> first | exact Or.inl h | exact Or.inr h
  · rintro (h|h) <;>
      obtain ⟨b,hs,he⟩ := h <;>
      refine ⟨b,?_,he⟩ <;> intro i hi <;>
      have hn : i ≠ (⟨r,hr⟩ : Fin n) := fun h => by have := congrArg Fin.val h; simp at this; omega
    · simpa [Function.update_of_ne hn] using hs i (by omega)
    · simpa [Function.update_of_ne hn] using hs i (by omega)

private theorem step {n c q r s : ℕ} (hr : r < n) (a : Fin n → Bool) (b : Bool)
    (w : SmallConstWires (c*3*n*2) s) (ptr : Fin c → Fin 3 → Fin s)
    (hptr : ∀ φ j l, evalWires w (encodeCNF φ) (ptr j l) = bit q (reached (r+1) a φ j l)) :
    ∃ (t : ℕ) (v : SmallConstWires (c*3*n*2) t) (o : Fin c → Fin 3 → Fin t),
      t=s+6*c ∧ Preserves (q:=q) w v ∧ ∀ φ j l, evalWires v (encodeCNF φ) (o j l) =
        bit q (reached r (Function.update a ⟨r,hr⟩ b) φ j l) := by
  classical
  let i : Fin n := ⟨r,hr⟩
  let e := finProdFinEquiv (m:=c) (n:=3)
  obtain ⟨t,v,o,ht,hp,ho⟩ := accumulate (q:=q) w (c*3)
    (fun k => ptr (e.symm k).1 (e.symm k).2) (fun k => slot (e.symm k).1 (e.symm k).2 i b)
  refine ⟨t,v,fun j l => o (e (j,l)),by omega,hp,?_⟩
  intro φ j l
  simp only [ho,Equiv.symm_apply_apply,hptr,read_slot]
  by_cases he : (φ j l).1 = i
  · have hval : (φ j l).1.val = r := congrArg Fin.val he
    simp [bit,reached,he,i,Prod.ext_iff,eq_comm]
  · have hv : (φ j l).1.val ≠ r := fun e => he (Fin.ext e)
    have hsame : r≤(φ j l).1.val ↔ r+1≤(φ j l).1.val := by omega
    have hslot : φ j l ≠ (i,b) := fun h => he (congrArg Prod.fst h)
    simp [hslot,bit,reached,hsame,Function.update_of_ne he,i] 

/-- Given the final literal bits, each clause needs two ORs and one multiplication into the prefix. -/
private theorem leaf {X : Type*} {I q s : ℕ} (w : SmallConstWires I s)
    (x : X → Fin I → ZMod q) (c : ℕ) (P : X → Fin c → Fin 3 → Prop) (p : Fin c → Fin 3 → Fin s)
    (hp : ∀ a j l, evalWires w (x a) (p j l) = bit q (P a j l)) :
    ∃ (t : ℕ) (v : SmallConstWires I t) (o : Fin t), t=s+7*c+1 ∧ Preserves (q:=q) w v ∧
      ∀ a, evalWires v (x a) o = bit q (∀ j, ∃ l, P a j l) := by
  classical
  induction c with
  | zero =>
    exact ⟨s+1,w.snoc .const1,Fin.last s,by simp,⟨Fin.castSucc,fun _ _ => by simp [evalWires]⟩,
      by intros; simp [evalWires,bit]⟩
  | succ c ih =>
    obtain ⟨t,v,o,ht,⟨lv,hv⟩,ho⟩ := ih (fun a j => P a j.castSucc) (fun j => p j.castSucc)
      (fun a j l => hp a j.castSucc l)
    let j := Fin.last c
    obtain ⟨r,u,b,hr,⟨lu,hu⟩,hb⟩ := disjunction (q:=q) v (lv (p j 0)) (lv (p j 1))
    obtain ⟨z,f,d,hz,⟨lf,hf⟩,hd⟩ := disjunction (q:=q) u b (lu (lv (p j 2)))
    let g := f.snoc (.mul (lf (lu o)) d)
    refine ⟨z+1,g,Fin.last z,by omega,
      ⟨fun i => (lf (lu (lv i))).castSucc,by intros; simp [g,evalWires,hf,hu,hv]⟩,?_⟩
    intro a
    simp only [g, evalWires, Fin.snoc_last, hf, hu, hv, ho, hd, hb, hp, bit_or, bit_and]
    congr 1
    apply propext
    constructor
    · rintro ⟨hprev,((h|h)|h)⟩
      · exact Fin.lastCases ⟨0,h⟩ hprev
      · exact Fin.lastCases ⟨1,h⟩ hprev
      · exact Fin.lastCases ⟨2,h⟩ hprev
    · intro hall
      refine ⟨fun k => hall k.castSucc,?_⟩
      obtain ⟨l,hl⟩ := hall j
      fin_cases l <;> tauto

private def treeSize (c : ℕ) : ℕ → ℕ
  | 0 => 7*c+1
  | r+1 => 2*treeSize c r+12*c+3

private theorem treeSize_formula (n c : ℕ) :
    treeSize c n + 12*c+3 = (19*c+4)*2^n := by
  induction n with
  | zero => simp [treeSize]; omega
  | succ n ih =>
    rw [treeSize,pow_succ]
    nlinarith only [ih]

/-- Starting from any circuit that holds the reached literals, append the two search
branches, preserving the input prefix and the first branch's output while building the second. -/
private theorem compile_tree {n c q : ℕ} (r : ℕ) (hr : r ≤ n) (a : Fin n → Bool)
    {s : ℕ} (w : SmallConstWires (c*3*n*2) s) (ptr : Fin c → Fin 3 → Fin s)
    (hp : ∀ φ j l, evalWires w (encodeCNF φ) (ptr j l) = bit q (reached r a φ j l)) :
    ∃ (t : ℕ) (v : SmallConstWires (c*3*n*2) t) (o : Fin t),
      t=s+treeSize c r ∧ Preserves (q:=q) w v ∧
      ∀ φ, evalWires v (encodeCNF φ) o = bit q (extendible r a φ) := by
  classical
  induction r generalizing s a with
  | zero =>
    obtain ⟨t,v,o,ht,pres,h⟩ := leaf w (fun φ : ThreeCNF n c => encodeCNF (q:=q) φ) c
      (reached 0 a) ptr hp
    exact ⟨t,v,o,by simp only [treeSize]; omega,pres,fun φ => by rw [extendible_zero]; exact h φ⟩
  | succ r ih =>
    have hlt : r < n := by omega
    obtain ⟨t,v,lf,ht,⟨lv,hv⟩,hf⟩ := step hlt a false w ptr hp
    obtain ⟨u,f,ff,hu,⟨lu,hu'⟩,hff⟩ := ih hlt.le _ v lf hf
    let saved j l := lu (lv (ptr j l))
    have hsaved (φ : ThreeCNF n c) j l :
        evalWires f (encodeCNF φ) (saved j l) = bit q (reached (r+1) a φ j l) := by
      simp only [saved,hu',hv,hp]
    obtain ⟨z,g,lt',hz,⟨lz,hz'⟩,hg⟩ := step hlt a true f saved hsaved
    obtain ⟨b,h,tt,hb,⟨lb,hb'⟩,htt⟩ := ih hlt.le _ g lt' hg
    obtain ⟨p,res,out,hrsz,⟨lr,hr'⟩,hor⟩ := disjunction (q:=q) h (lb (lz ff)) tt
    refine ⟨p,res,out,by rw [treeSize]; omega,⟨fun i => lr (lb (lz (lu (lv i)))),?_⟩,?_⟩
    · intros; simp only [hr',hb',hz',hu',hv]
    · intro φ
      simp only [hor,hb',hz',hff,htt,bit_or]
      rw [extendible_succ hlt]

end OpenProblems.HighSparkGapSVP_V2.PrefixTree
open OpenProblems.HighSparkGapSVP_V2.PrefixTree

theorem solution (n c q : ℕ) :
    ∃ (s : ℕ) (w : SmallConstWires (c*3*n*2) s) (b : Fin s),
      s + 12*c+2 = (19*c+4)*2^n ∧
      (∀ φ : ThreeCNF n c, isSatCNF φ → evalWires w (encodeCNF (q:=q) φ) b = 1) ∧
      (∀ φ : ThreeCNF n c, ¬isSatCNF φ → evalWires w (encodeCNF (q:=q) φ) b = 0) := by
  classical
  let init : SmallConstWires (c*3*n*2) 1 := .snoc .empty .const0
  let a : Fin n → Bool := fun _ => false
  have hstart (φ : ThreeCNF n c) (j : Fin c) (l : Fin 3) :
      evalWires init (encodeCNF φ) 0 = bit q (reached n a φ j l) := by
    have hi := (φ j l).1.isLt
    change evalWires init (encodeCNF φ) (Fin.last 0) = _
    simp only [init,evalWires,Fin.snoc_last]
    simp [bit,reached,show ¬n ≤ (φ j l).1.val by omega]
  obtain ⟨s,w,b,hs,_,h⟩ := compile_tree n le_rfl a init (fun _ _ => 0) hstart
  have hsat (φ : ThreeCNF n c) : extendible n a φ ↔ isSatCNF φ := by
    constructor
    · rintro ⟨a,_,ha⟩; exact ⟨a,ha⟩
    · rintro ⟨b,hb⟩
      exact ⟨b,fun i hi => False.elim (Nat.not_le_of_lt i.isLt hi),hb⟩
  refine ⟨s,w,b,by have := treeSize_formula n c; omega,?_,?_⟩
  · intro φ hφ
    simp [h,hsat,bit,hφ]
  · intro φ hφ
    simp [h,hsat,bit,hφ]
