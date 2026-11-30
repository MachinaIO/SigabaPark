import Definitions.Def_Foundations_PrimeShamirLinearWords
import Definitions.Def_Foundations_PrimeShamirSpecial

/-! Prime-field Shamir and additive sharing on fixed-width little-endian words.
Reconstruction compiles public interpolation weights for a fixed qualified
coalition. The bounds count those weights in the machine description. -/
namespace Foundations.PrimeShamirTapeSchemes
open SigabaNeo Cslib SigabaNeo.Lattices.Algo PrimeShamirTape PrimeShamirWords
open Cslib.Crypto.Protocols.SecretSharing
variable {q : ℕ} [Fact q.Prime]

def pack (w : ℕ) {m : ℕ} (y : Fin m → ZMod q) :=
  (List.ofFn (fun i => toBits w (y i).val)).flatten

@[simp] theorem pack_length (w : ℕ) {m : ℕ} (y : Fin m → ZMod q) : (pack w y).length=w*m := by
  simp [pack,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]

theorem unpack_pack {w : ℕ} (h : q≤2^w) {m : ℕ} (y : Fin m → ZMod q) :
    LinearSigma.unpack q w m (pack w y)=y := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [show pack w y=toBits w (y 0).val ++ pack w (fun j => y j.succ) by simp [pack,List.ofFn_succ]]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [LinearSigma.unpack,ModArith.toBits_lt_val ((y 0).val_lt.trans_le h)]
    · simpa [LinearSigma.unpack] using congrFun (ih (fun j => y j.succ)) j

noncomputable def recovery (w : ℕ) {m : ℕ} (c : Fin m → ZMod q) :=
  sampler w (w*m) 0 [row (n := w*m) (chunks w m c)]

theorem recover {w : ℕ} (hw : 2*q≤2^w) {m : ℕ} (c y : Fin m → ZMod q) :
    (recovery w c).run (pack w y) = PMF.pure (toBits w (∑ i,c i*y i).val) := by
  have h := law hw [row (n := w*m) (chunks w m c)] (pack w y) 0 (by simp)
  simp only [pack_length,BitString.uniformList_zero,PMF.pure_map,List.append_nil,value,
    List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil] at h
  rw [recovery,h,row_score _ _ _ (chunks_length ..) (pack_length ..),
    chunks_score _ _ _ _ (pack_length ..),unpack_pack (by omega)]

theorem recovery_cost (w : ℕ) {m : ℕ} (c : Fin m → ZMod q) : (recovery w c).cost ≤
    1000000000000000000*(w*m+work w (w*m) 1 0+10)^3 := by
  exact cost .. 

def shamirRow {N : ℕ} (p : Shamir.Params (ZMod q) (Fin N)) (i : Fin N) : Form q p.threshold :=
  (1,fun j => (p.point i)^(j.val+1))

theorem shamir_eval {N : ℕ} (p : Shamir.Params (ZMod q) (Fin N)) (i : Fin N)
    (r : Fin p.threshold → ZMod q) (a : ZMod q) : eval (shamirRow p i) a r=Shamir.share p r a i := by
  let f := Shamir.Polynomial.tailPolynomial p.threshold r
  have d := Shamir.Polynomial.tailPolynomial_degree_lt p.threshold r
  have e : f.eval (p.point i)=∑ j : Fin p.threshold, r j*(p.point i)^j.val := by
    by_cases hz : f=0
    · have hr (j : Fin p.threshold) : r j=0 := by
        rw [← Shamir.Polynomial.tailPolynomial_coeff p.threshold r j]; change f.coeff _=0; simp [hz]
      simp [hz,hr]
    · have hd : f.natDegree<p.threshold := by
        change f.degree<_ at d
        rwa [Polynomial.degree_eq_natDegree hz, Nat.cast_lt] at d
      rw [Polynomial.eval_eq_sum_range' hd,← Fin.sum_univ_eq_sum_range]
      simp [f]
  change _ = (Shamir.Polynomial.sharingPolynomial a f).eval _
  rw [Shamir.Polynomial.sharingPolynomial_eval,e,Finset.mul_sum]
  simp only [eval,shamirRow,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]; ring

def additiveRow {k : ℕ} : Fin (k+1) → Form q k :=
  Fin.lastCases (1,fun _ => -1) (fun i => (0,fun j => if j=i then 1 else 0))

theorem additive_eval {k : ℕ} (i : Fin (k+1)) (r : Fin k → ZMod q) (a : ZMod q) :
    eval (additiveRow i) a r=PrimeShamirSpecial.addShare r a i := by
  induction i using Fin.lastCases with
  | last => simp [eval,additiveRow,PrimeShamirSpecial.addShare,sub_eq_add_neg]
  | cast i => simp [eval,additiveRow,PrimeShamirSpecial.addShare,ite_mul]

noncomputable def sharing (w b : ℕ) {N k : ℕ} (c : Fin N → Form q k) :=
  dealer w b (List.ofFn c)

theorem sharing_law {w : ℕ} (hw : 2*q≤2^w) (b : ℕ) {N k : ℕ} (c : Fin N → Form q k) (a : ZMod q) :
    (sharing w b c).run (toBits w a.val) =
      (LinearSigma.draws q b k).map (fun r => pack w (fun i => eval (c i) a r)) := by
  have h := deal hw b (List.ofFn c) (toBits w a.val) (length_toBits ..)
  unfold output at h
  simpa [sharing,pack,List.map_ofFn,Function.comp_def,ModArith.toBits_lt_val (a.val_lt.trans_le (show q≤2^w by omega))] using h

theorem sharing_cost (w b : ℕ) {N k : ℕ} (c : Fin N → Form q k) : (sharing w b c).cost ≤
    1000000000000000000*(w+work w (w+b*k) N (b*k)+10)^3 := by
  simpa [sharing] using dealer_cost w b k (List.ofFn c)

noncomputable def lagrange {N m : ℕ} (p : Shamir.Params (ZMod q) (Fin N)) (idx : Fin m → Fin N)
    (j : Fin m) := (Lagrange.basis Finset.univ (p.point ∘ idx) j).eval 0

theorem shamir_recover {w N m : ℕ} (hw : 2*q≤2^w) (p : Shamir.Params (ZMod q) (Fin N))
    (idx : Fin m → Fin N) (hi : Function.Injective idx) (hm : p.threshold<m)
    (r : Fin p.threshold → ZMod q) (a : ZMod q) :
    (recovery w (lagrange p idx)).run (pack w (fun j => Shamir.share p r a (idx j))) =
      PMF.pure (toBits w a.val) := by
  rw [recover hw]
  let f := Shamir.Polynomial.sharingPolynomial a (Shamir.Polynomial.tailPolynomial p.threshold r)
  have hd := Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ a _ r
  have hg : f.degree < (Finset.univ : Finset (Fin m)).card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    exact lt_of_lt_of_le hd (by exact_mod_cast hm)
  have he := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate (v := p.point ∘ idx)
    (p.point_injective.comp hi).injOn hg)
  have hs : a=∑ j, lagrange p idx j*Shamir.share p r a (idx j) := by
    simpa [f,lagrange,Lagrange.interpolate_apply,Polynomial.eval_finsetSum,Shamir.share,
      Function.comp_def,mul_comm] using he
  rw [← hs]

end Foundations.PrimeShamirTapeSchemes
