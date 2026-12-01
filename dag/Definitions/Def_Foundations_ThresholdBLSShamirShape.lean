import Definitions.Def_Foundations_ThresholdBLSSelectedView
import Definitions.Def_Foundations_ThresholdBLSShamirSource

/-! The original Shamir choice selects one row per owner. Unauthorized Shamir choices
give exactly the denied systems required by the compiled grouped installer. -/
namespace Foundations.ThresholdBLSShamirShape
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSelection
open ThresholdBLSShamirDomain Cslib.Crypto.Protocols.SecretSharing
abbrev one (n d : ℕ) : Fin n → ℕ := fun _ => 1
noncomputable def matrix (P : Certified.Params) (n d : ℕ) (j : Row (one n d)) : ThresholdSpanTape.Linear P.val.q d :=
  if h : d<n ∧ n<P.val.q then ThresholdBLSShamir.matrix P (params P h.1 h.2) j.1 else 0
theorem matrix_at (P : Certified.Params) {n d : ℕ} (j : Row (one n d)) (hd : d<n) (hn : n<P.val.q) :
    matrix P n d j=ThresholdBLSShamir.matrix P (params P hd hn) j.1 := by
  unfold matrix
  exact dif_pos ⟨hd,hn⟩
noncomputable abbrev shape (P : Certified.Params) (cap : Limits) : ThresholdBLSChoiceKernel.Inputs :=
  ⟨P,cap.roster,cap.dimension,cap.roster,one,matrix P⟩
theorem count (P : Certified.Params) (cap : Limits) (c : Choice) : (ThresholdBLSChoiceKernel.ns (shape P cap) c).sum=c.n := by
  change (List.ofFn (fun _ : Fin c.n => (1:ℕ))).sum=c.n
  simp [List.ofFn_const]
theorem denied (P : Certified.Params) (c : Choice) (hd : c.d<c.n) (hn : c.n<P.val.q) (small : c.coalition.card≤c.d) :
    ¬ThresholdSpanSharing.accepts (matrix P c.n c.d) (ThresholdBLSSpan.rows Sigma.fst c.coalition) := by
  intro yes
  let p := params P hd hn
  have below : ¬Shamir.authorized p c.coalition := by change ¬ c.d+1≤c.coalition.card;omega
  let u := ThresholdBLSShamirProduct.direction P p c.coalition below
  obtain ⟨w,l⟩ := ThresholdSpanSharing.reconstruct _ _ yes
  have hz (j : ThresholdBLSSpan.rows (I:=Row (one c.n c.d)) Sigma.fst c.coalition) : matrix P c.n c.d j (1,u)=0 := by
    rw [matrix_at P _ hd hn]
    exact ThresholdBLSShamirProduct.hidden P p c.coalition below _ (Finset.mem_filter.mp j.property).2
  have bad := l 1 u
  simp only [hz,mul_zero,Finset.sum_const_zero] at bad
  exact zero_ne_one bad
def words {n d : ℕ} (f : Row (one n d) → W) := List.ofFn (fun j => f ⟨j,0⟩)
theorem singleton {n d : ℕ} (f : Row (one n d) → W) :
    grouped (one n d) f=encodeTuple ((words f).map (fun y => encodeTuple [y])) := by
  simp [grouped,words,one,List.ofFn_succ,List.map_ofFn,Function.comp_def]
end Foundations.ThresholdBLSShamirShape
