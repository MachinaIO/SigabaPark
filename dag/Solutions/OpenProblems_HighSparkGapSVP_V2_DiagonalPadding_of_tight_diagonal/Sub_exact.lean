import Definitions.Def_Open_HighSparkGapSVP_V2

namespace OpenProblems.HighSparkGapSVP_V2.DiagonalPadding

private def pad {n c : ℕ} (hc : n ≤ c) (φ : ThreeCNF n c) : ThreeCNF c c :=
  fun j l => ((φ j l).1.castLE hc,(φ j l).2)

private theorem pad_sat {n c : ℕ} (hc : n ≤ c) (φ : ThreeCNF n c) :
    isSatCNF (pad hc φ) ↔ isSatCNF φ := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨fun i => a (i.castLE hc),ha⟩
  · rintro ⟨a,ha⟩
    refine ⟨fun i => if h : i.val < n then a ⟨i,h⟩ else false,?_⟩
    intro j
    obtain ⟨l,hl⟩ := ha j
    exact ⟨l,by simpa [pad,(φ j l).1.isLt] using hl⟩

private def pack {n c : ℕ} (j : Fin (c*3)) (v : Fin n) (b : Fin 2) :=
  finProdFinEquiv (finProdFinEquiv (j,v),b)

private theorem read_pack {q n c : ℕ} (φ : ThreeCNF n c) (j : Fin (c*3)) (v : Fin n) (b : Fin 2) :
    encodeCNF (q:=q) φ (pack j v b) =
      if (φ j.divNat j.modNat).1.val = v.val ∧ (φ j.divNat j.modNat).2 = (b.val % 2 == 1)
      then 1 else 0 := by
  have hn : 0 < n := by have := v.isLt; omega
  have he : ∀ {m d : ℕ} (i : Fin m) (k : Fin d), 0 < d →
      (finProdFinEquiv (i,k)).val / d = i.val ∧ (finProdFinEquiv (i,k)).val % d = k.val := by
    intro m d i k hd
    change (k.val+d*i.val)/d = i.val ∧ (k.val+d*i.val)%d=k.val
    simp [Nat.add_mul_div_left _ _ hd,Nat.mod_eq_of_lt k.isLt,Nat.div_eq_of_lt k.isLt]
  have h2 := he (finProdFinEquiv (j,v)) b (by decide)
  have h1 := he j v hn
  have hrow : j.val/3 < c := j.divNat.isLt
  simp only [encodeCNF,pack,h2.1,h2.2,h1.1,h1.2,dite_eq_left hrow,dite_eq_left (Nat.mod_lt _ (by decide : 0<3)),Nat.mod_eq_of_lt b.isLt]
  rfl

private def idx {n c : ℕ} (i : Fin (c*3*c*2)) : Option (Fin (c*3*n*2)) :=
  let p := finProdFinEquiv.symm i
  let v := finProdFinEquiv.symm p.1
  if h : v.2.val < n then some (pack v.1 ⟨v.2.val,h⟩ p.2) else none

private theorem read_idx {q n c : ℕ} (hc : n ≤ c) (φ : ThreeCNF n c) (i : Fin (c*3*c*2)) :
    (idx (n:=n) i).elim 0 (encodeCNF (q:=q) φ) = encodeCNF (pad hc φ) i := by
  obtain ⟨⟨t,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j,v⟩,rfl⟩ := finProdFinEquiv.surjective t
  change _ = encodeCNF (pad hc φ) (pack j v b)
  rw [read_pack]
  by_cases h : v.val < n
  · by_cases hh : (φ j.divNat j.modNat).1.val = v.val ∧ (φ j.divNat j.modNat).2 = (b.val % 2 == 1) <;> simp [idx,h,read_pack,pad,hh]
  · have hne : (φ j.divNat j.modNat).1.val ≠ v.val := by have := (φ j.divNat j.modNat).1.isLt; omega
    simp [idx,h,pad,hne]

private def rewireGate {I J s : ℕ} (f : Fin I → Option (Fin J)) : SmallGate I s → SmallGate J s
  | .const0 => .const0
  | .const1 => .const1
  | .input i => (f i).elim .const0 SmallGate.input
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j

private def rewire {I J : ℕ} (f : Fin I → Option (Fin J)) {s : ℕ} : SmallConstWires I s → SmallConstWires J s
  | .empty => .empty
  | .snoc prev g => (rewire f prev).snoc (rewireGate f g)

private theorem eval_rewire {I J s q : ℕ} (f : Fin I → Option (Fin J))
    (w : SmallConstWires I s) (x : Fin J → ZMod q) (y : Fin I → ZMod q)
    (hy : ∀ i, (f i).elim 0 x = y i) :
    evalWires (rewire f w) x = evalWires w y := by
  induction w with
  | empty => rfl
  | snoc w g ih =>
    simp only [rewire,evalWires,ih]
    congr 1
    cases g with
    | input i => cases h : f i <;> simpa [rewireGate,h] using hy i
    | _ => rfl

/-- A square reduction with the three strengthened budgets transfers to an arbitrary
smaller variable set with the same clause count and the same number of gates. -/
private theorem diagonal_to_shape {n c q N m τY τN k S : ℕ} (hn : 4 ≤ n) (hc : n ≤ c)
    (red : ThreeCNF c c → Matrix (Fin N) (Fin m) (ZMod q))
    (hspec : isPolyBitHighSparkSpec c c q N m τY τN k S red)
    (hq : q ≤ 2^(8*(c+5))) (hN : N ≤ 64*(c+5)^2) (hS : S ≤ 64*(c+5)^4) :
    ∃ red' : ThreeCNF n c → Matrix (Fin N) (Fin m) (ZMod q),
      isPolyBitHighSparkSpec n c q N m τY τN k S red' := by
  obtain ⟨prime,_,hm,h2m,_,_,hy,hgap,ht,hk,hmk,⟨C,hC⟩,hr⟩ := hspec
  have hL : c+5 ≤ n+c+1 := by omega
  refine ⟨fun φ => red (pad hc φ),prime,hq.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    hc.trans hm,h2m,hN.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _)),
    hS.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _)),hy,hgap,ht,hk,hmk,?_,?_⟩
  · refine ⟨⟨rewire idx C.wires,C.outputs⟩,?_⟩
    intro φ i j
    change red (pad hc φ) i j = evalWires (rewire idx C.wires) (encodeCNF φ) (C.outputs (flatIdx i j))
    rw [hC]
    simp only [evalSmallConstCircuit]
    rw [eval_rewire idx C.wires (encodeCNF φ) (encodeCNF (pad hc φ)) (read_idx hc φ)]
  · intro φ
    obtain ⟨hs,hyes,hno⟩ := hr (pad hc φ)
    exact ⟨hs,fun h => hyes ((pad_sat hc φ).2 h),fun h => hno (fun h' => h ((pad_sat hc φ).1 h'))⟩

end OpenProblems.HighSparkGapSVP_V2.DiagonalPadding

open OpenProblems.HighSparkGapSVP_V2 OpenProblems.HighSparkGapSVP_V2.DiagonalPadding

theorem solution
    (diag : ∀ c : ℕ, 4 ≤ c →
      ∃ (q N m τY τN k S : ℕ) (red : ThreeCNF c c → Matrix (Fin N) (Fin m) (ZMod q)),
        isPolyBitHighSparkSpec c c q N m τY τN k S red ∧
        q ≤ 2^(8*(c+5)) ∧ N ≤ 64*(c+5)^2 ∧ S ≤ 64*(c+5)^4) :
    ∀ (n c : ℕ), 4 ≤ n → n ≤ c →
      ∃ (q N m τY τN k S : ℕ) (red : ThreeCNF n c → Matrix (Fin N) (Fin m) (ZMod q)),
        isPolyBitHighSparkSpec n c q N m τY τN k S red := by
  intro n c hn hc
  obtain ⟨q,N,m,Y,D,k,S,red,h,hq,hN,hS⟩ := diag c (hn.trans hc)
  obtain ⟨red',h'⟩ := diagonal_to_shape hn hc red h hq hN hS
  exact ⟨q,N,m,Y,D,k,S,red',h'⟩

