import Definitions.Def_Foundations_PrimeShamirMatrixTape
import Definitions.Def_Foundations_LinearSigma_VectorDraw

/-! Binary encoding of field-linear forms for prime-field sharing. Coefficients
are grouped by input word. Each fair-bit block is reduced modulo the field
order and the full vector is sampled by one execution of the tape machine. -/
namespace Foundations.PrimeShamirWords
open SigabaNeo Cslib SigabaNeo.Lattices.Algo PrimeShamirTape
variable {q : ℕ} [NeZero q]

def score : List (ZMod q) → List Bool → ZMod q
  | a::as,b::bs => (if b then a else 0)+score as bs
  | _,_ => 0

def powers : ℕ → ZMod q → List (ZMod q)
  | 0,_ => []
  | w+1,a => a::powers w (2*a)

@[simp] theorem powers_length (w : ℕ) (a : ZMod q) : (powers w a).length=w := by
  induction w generalizing a <;> simp [powers, *]

theorem powers_score (u : List Bool) (a : ZMod q) : score (powers u.length a) u=a*(val u : ℕ) := by
  induction u generalizing a with
  | nil => simp [powers,score,val]
  | cons b bs ih => cases b <;> simp [powers,score,ih,val_cons] <;> ring

theorem append_score (ws zs : List (ZMod q)) (u v : List Bool) (h : ws.length=u.length) :
    score (ws++zs) (u++v)=score ws u+score zs v := by
  induction ws generalizing u with
  | nil => cases u <;> simp_all [score]
  | cons a as ih => cases u <;> simp_all [score,add_assoc]

def row {n : ℕ} (ws : List (ZMod q)) : Row q n := fun i => ws[i.val]?.getD 0

theorem row_score (n : ℕ) (ws : List (ZMod q)) (u : List Bool) (hw : ws.length=n) (hu : u.length=n) :
    BitString.SubsetSum.hash (row (n := n) ws) (fun i => u[i.val]?.getD false)=score ws u := by
  induction n generalizing u ws with
  | zero => simp_all [score,BitString.SubsetSum.hash]
  | succ n ih =>
    cases ws with
    | nil => simp at hw
    | cons a as =>
      cases u with
      | nil => simp at hu
      | cons b bs =>
        have ht := ih as bs (by simpa using hw) (by simpa using hu)
        simp only [BitString.SubsetSum.hash,Fin.sum_univ_succ,row,Fin.val_zero,Fin.val_succ,
          List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,score] at ht ⊢
        exact congrArg ((if b then a else 0)+·) ht

def chunks (b : ℕ) : (k : ℕ) → (Fin k → ZMod q) → List (ZMod q)
  | 0,_ => []
  | k+1,c => powers b (c 0) ++ chunks b k (fun i => c i.succ)

@[simp] theorem chunks_length (b k : ℕ) (c : Fin k → ZMod q) : (chunks b k c).length=b*k := by
  induction k <;> simp [chunks, *,Nat.mul_succ,Nat.add_comm]

theorem chunks_score (b k : ℕ) (c : Fin k → ZMod q) (u : List Bool) (hu : u.length=b*k) :
    score (chunks b k c) u=∑ i, c i * LinearSigma.unpack q b k u i := by
  induction k generalizing u with
  | zero => simp [chunks,score]
  | succ k ih =>
    have hb : (u.take b).length=b := by simp [hu,Nat.mul_succ]
    have hd : (u.drop b).length=b*k := by simp [hu,Nat.mul_succ]
    rw [chunks,← List.take_append_drop b u]
    rw [append_score _ _ _ _ (by simp [hb])]
    have hh := powers_score (u.take b) (c 0)
    rw [hb] at hh
    rw [hh,ih _ _ hd,List.take_append_drop]
    simp [Fin.sum_univ_succ,LinearSigma.unpack]

abbrev Form (q k : ℕ) := ZMod q × (Fin k → ZMod q)

def coeffs {k : ℕ} (w b : ℕ) (c : Form q k) : Row q (w+b*k) :=
  row (powers w c.1 ++ chunks b k c.2)

def eval {k : ℕ} (c : Form q k) (a : ZMod q) (r : Fin k → ZMod q) :=
  c.1*a + ∑ i, c.2 i*r i

def output (w : ℕ) {k : ℕ} (cs : List (Form q k)) (a : ZMod q) (r : Fin k → ZMod q) :=
  (cs.map (fun c => toBits w (eval c a r).val)).flatten

noncomputable def dealer (w b : ℕ) {k : ℕ} (cs : List (Form q k)) :=
  sampler w w (b*k) (cs.map (coeffs w b))

theorem deal {w : ℕ} (hw : 2*q≤2^w) (b : ℕ) {k : ℕ} (cs : List (Form q k)) (u : List Bool)
    (hu : u.length=w) :
    (dealer w b cs).run u=(LinearSigma.draws q b k).map (output w cs (val u : ℕ)) := by
  unfold dealer
  have h := law hw (cs.map (coeffs w b)) u (b*k) (by rw [hu])
  rw [hu] at h
  rw [h,← LinearSigma.unpack_uniform,PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  intro v hv
  have hv' := BitString.length_of_mem_support_uniformList hv
  unfold value output
  simp only [List.map_map,Function.comp_apply]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply,coeffs]
  rw [row_score _ _ _ (by simp) (by simp [hu,hv']),append_score _ _ _ _ (by simp [hu]),
    show score (powers w c.1) u=_ from hu ▸ powers_score u c.1,chunks_score _ _ _ _ hv']
  rfl

theorem dealer_cost (w b k : ℕ) (cs : List (Form q k)) :
    (dealer w b cs).cost ≤ 1000000000000000000*(w+work w (w+b*k) cs.length (b*k)+10)^3 := by
  simpa [dealer] using cost w w (b*k) (cs.map (coeffs w b))

end Foundations.PrimeShamirWords
