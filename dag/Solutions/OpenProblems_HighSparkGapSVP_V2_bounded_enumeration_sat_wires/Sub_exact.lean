import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

namespace OpenProblems.HighSparkGapSVP_V2.Brute

private inductive Formula (I : ℕ) where
  | const (b : Bool)
  | input (i : Fin I)
  | combine (conj : Bool) (x y : Formula I)

private def cost {I : ℕ} : Formula I → ℕ
  | .const _ | .input _ => 1
  | .combine _ l r => cost l + cost r + 3

private def value {I : ℕ} (x : Fin I → Bool) : Formula I → Bool
  | .const b => b
  | .input i => x i
  | .combine c l r => if c then value x l && value x r else value x l || value x r

private def Extends {I q s t : ℕ} (w : SmallConstWires I s) (v : SmallConstWires I t) :=
  ∃ lift : Fin s → Fin t, ∀ (x : Fin I → ZMod q) i, evalWires v x (lift i) = evalWires w x i

private theorem compile {I q : ℕ} (e : Formula I) {s : ℕ} (w : SmallConstWires I s) :
    ∃ (t : ℕ) (v : SmallConstWires I t) (out : Fin t), t ≤ s+cost e ∧ Extends (q:=q) w v ∧
    ∀ (x : Fin I → Bool), evalWires v (fun i => if x i then (1:ZMod q) else 0) out =
      if value x e then 1 else 0 := by
  induction e generalizing s with
  | const b =>
    cases b
    · exact ⟨s+1,w.snoc .const0,Fin.last s,le_rfl,⟨Fin.castSucc, fun _ _ => by simp [evalWires]⟩,
        fun _ => by simp [evalWires,value]⟩
    · exact ⟨s+1,w.snoc .const1,Fin.last s,le_rfl,⟨Fin.castSucc, fun _ _ => by simp [evalWires]⟩,
        fun _ => by simp [evalWires,value]⟩
  | input i => exact ⟨s+1,w.snoc (.input i),Fin.last s,le_rfl,⟨Fin.castSucc, fun _ _ => by simp [evalWires]⟩,
        fun x => by cases h : x i <;> simp [evalWires,value,h]⟩
  | combine conj a b ihl ihr =>
    obtain ⟨r,u,i,hr,⟨la,ha⟩,hi⟩ := ihl w
    obtain ⟨z,f,j,hz,⟨lb,hb⟩,hj⟩ := ihr u
    let mul := f.snoc (.mul (lb i) j)
    let add := mul.snoc (.add (lb i).castSucc j.castSucc)
    let res := add.snoc (.sub (Fin.last (z+1)) (Fin.last z).castSucc)
    let out : Fin (z+3) := if conj then (Fin.last z).castSucc.castSucc else Fin.last (z+2)
    refine ⟨z+3,res,out,by simp only [cost]; omega,⟨fun k => (lb (la k)).castSucc.castSucc.castSucc,?_⟩,?_⟩
    · intro x i; simp [res,add,mul,evalWires,hb,ha]
    · intro x
      cases conj <;> cases h1 : value x a <;> cases h2 : value x b <;>
        simp [res,add,mul,out,evalWires,hb,hi,hj,h1,h2,value]

private def allAny {I : ℕ} (conj : Bool) (xs : List (Formula I)) : Formula I :=
  xs.foldr (Formula.combine conj) (Formula.const conj)

private theorem cost_allAny {I : ℕ} (c : Bool) (xs : List (Formula I)) (d : ℕ)
    (h : ∀ e ∈ xs, cost e ≤ d) : cost (allAny c xs) ≤ 1+xs.length*(d+3) := by
  induction xs with
  | nil => simp [allAny,cost]
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    change cost a + cost (allAny c l) + 3 ≤ _
    simp only [List.length_cons, Nat.succ_mul]; omega

private theorem all_value {I : ℕ} (x : Fin I → Bool) (xs : List (Formula I)) :
    value x (allAny true xs) = true ↔ ∀ e ∈ xs, value x e = true := by
  induction xs with
  | nil => simp [allAny,value]
  | cons a l ih =>
    change (value x a && value x (allAny true l)) = true ↔ _
    simp [ih]

private theorem any_value {I : ℕ} (x : Fin I → Bool) (xs : List (Formula I)) :
    value x (allAny false xs) = true ↔ ∃ e ∈ xs, value x e = true := by
  induction xs with
  | nil => simp [allAny,value]
  | cons a l ih =>
    change (value x a || value x (allAny false l)) = true ↔ _
    simp [ih]

private def slot {n c : ℕ} (C : Fin c) (l : Fin 3) (v : Fin n) (b : Bool) :
    Fin (c*3*n*2) :=
  flatIdx (flatIdx (flatIdx C l) v) (if b then (1:Fin 2) else 0)

private def indicators {n c : ℕ} (φ : ThreeCNF n c) (idx : Fin (c*3*n*2)) : Bool :=
  let b : Bool := idx.val % 2 == 1
  let r1 := idx.val / 2
  let vNat := r1 % n
  let r2 := r1 / n
  let lNat := r2 % 3
  let cNat := r2 / 3
  if hc : cNat < c then
    if hl : lNat < 3 then
      decide ((φ ⟨cNat,hc⟩ ⟨lNat,hl⟩).1.val = vNat ∧ (φ ⟨cNat,hc⟩ ⟨lNat,hl⟩).2 = b)
    else false
  else false

private theorem encode_eq {n c q : ℕ} (φ : ThreeCNF n c) :
    encodeCNF (q:=q) φ = fun i => if indicators φ i then (1:ZMod q) else 0 := by
  funext i
  have hl : i.val / 2 / n % 3 < 3 := Nat.mod_lt _ (by decide)
  by_cases hc : i.val / 2 / n / 3 < c <;> simp [encodeCNF, indicators, hc, hl]

private theorem at_slot {n c : ℕ} (φ : ThreeCNF n c) (j : Fin c) (l : Fin 3)
    (v : Fin n) (b : Bool) :
    indicators φ (slot j l v b) = true ↔ φ j l = (v,b) := by
  have hn : 0 < n := Nat.zero_lt_of_lt v.isLt
  have hj : (j.val*3+l.val)/3=j.val := by omega
  cases b <;>
    simp [hj,indicators,slot,flatIdx,
      Nat.mul_add_div, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt l.isLt,
      Nat.div_eq_of_lt v.isLt, hn, j.isLt, l.isLt,
      Nat.mul_comm, Prod.ext_iff, Fin.ext_iff]

private def literal {n c : ℕ} (a : Fin n → Bool) (j : Fin c) (l : Fin 3) :
    Formula (c*3*n*2) :=
  allAny false (List.ofFn (fun v : Fin n => .input (slot j l v (a v))))

private def clause {n c : ℕ} (a : Fin n → Bool) (j : Fin c) : Formula (c*3*n*2) :=
  allAny false (List.ofFn (fun l : Fin 3 => literal a j l))

private def assign {n c : ℕ} (a : Fin n → Bool) : Formula (c*3*n*2) :=
  allAny true (List.ofFn (fun j : Fin c => clause a j))

private noncomputable def satExpr (n c : ℕ) : Formula (c*3*n*2) :=
  allAny false ((Finset.univ : Finset (Fin n → Bool)).toList.map (assign (c:=c)))

private theorem sound {n c : ℕ} (φ : ThreeCNF n c) :
    value (indicators φ) (satExpr n c) = true ↔ isSatCNF φ := by
  classical
  have hl (a : Fin n → Bool) (j : Fin c) (l : Fin 3) :
      value (indicators φ) (literal a j l) = true ↔ a (φ j l).1 = (φ j l).2 := by
    simp only [literal,any_value,List.mem_ofFn,exists_exists_eq_and, value, at_slot]
    constructor
    · rintro ⟨v,h⟩; simp [h]
    · intro h; exact ⟨(φ j l).1, by simp [h]⟩
  have hj (a : Fin n → Bool) (j : Fin c) :
      value (indicators φ) (clause a j) = true ↔ ∃ l, a (φ j l).1 = (φ j l).2 := by
    simp only [clause,any_value, List.mem_ofFn,exists_exists_eq_and,hl]
  have ha (a : Fin n → Bool) : value (indicators φ) (assign (c:=c) a) = true ↔ evalCNF φ a := by
    simp [assign,all_value,List.mem_ofFn,hj,evalCNF]
  simp [satExpr,any_value,ha,isSatCNF]

private theorem bounded (n c : ℕ) : cost (satExpr n c) ≤ 1+2^n*(4+c*(16+12*n)) := by
  classical
  have hl (a : Fin n → Bool) (j : Fin c) (l : Fin 3) :
      cost (literal a j l) ≤ 1+4*n := by
    apply le_trans (cost_allAny _ _ 1 ?_)
    · simp [Nat.mul_comm]
    · intro e he; obtain ⟨v,rfl⟩ := List.mem_ofFn.mp he; rfl
  have hj (a : Fin n → Bool) (j : Fin c) : cost (clause a j) ≤ 13+12*n := by
    apply le_trans (cost_allAny _ _ (1+4*n) ?_)
    · simp; omega
    · intro e he; obtain ⟨l,rfl⟩ := List.mem_ofFn.mp he; exact hl _ _ _
  have ha (a : Fin n → Bool) : cost (assign (c:=c) a) ≤ 1+c*(16+12*n) := by
    apply le_trans (cost_allAny _ _ (13+12*n) ?_)
    · simp; ring_nf; rfl
    · intro e he; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he; exact hj _ _
  apply le_trans (cost_allAny _ _ (1+c*(16+12*n)) ?_)
  · simp [Finset.length_toList]; ring_nf; rfl
  · intro e he; obtain ⟨a,_,rfl⟩ := List.mem_map.mp he; exact ha _


end OpenProblems.HighSparkGapSVP_V2.Brute

open OpenProblems.HighSparkGapSVP_V2.Brute

theorem solution (n c q : ℕ) (hn : 4 ≤ n) (hc : n ≤ c)
    (hvars : 2^n ≤ (n+c+1)^2) :
    ∃ (s : ℕ) (w : SmallConstWires (c*3*n*2) s) (b : Fin s),
      s ≤ 32*(n+c+1)^4 ∧
      (∀ φ : ThreeCNF n c, isSatCNF φ → evalWires w (encodeCNF (q:=q) φ) b = 1) ∧
      (∀ φ : ThreeCNF n c, ¬isSatCNF φ → evalWires w (encodeCNF (q:=q) φ) b = 0) := by
  classical
  obtain ⟨s,w,b,hs,_,hv⟩ := compile (q:=q) (satExpr n c) .empty
  refine ⟨s,w,b,?_,?_,?_⟩
  · have hct := bounded n c
    let d := n+c+1
    have hn' : n ≤ d := by dsimp [d]; omega
    have hc' : c ≤ d := by dsimp [d]; omega
    have hd : 9 ≤ d := by dsimp [d]; omega
    have hcoeff : 4 + c*(16+12*n) ≤ 30*d^2 := by
      nlinarith [Nat.mul_le_mul hc' hn', Nat.mul_le_mul_left d hd]
    have hmain := Nat.mul_le_mul hvars hcoeff
    change 2^n * (4+c*(16+12*n)) ≤ d^2*(30*d^2) at hmain
    change s ≤ 32*d^4
    nlinarith [show 0 < d^4 by positivity]
  · intro φ hφ
    rw [encode_eq, hv, (sound φ).mpr hφ]
    rfl
  · intro φ hφ
    have he : value (indicators φ) (satExpr n c) = false := by
      cases h : value (indicators φ) (satExpr n c) <;> simp_all [sound]
    rw [encode_eq, hv, he]
    rfl
