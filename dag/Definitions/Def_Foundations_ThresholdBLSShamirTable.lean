import Definitions.Def_Foundations_ThresholdBLSDimensionTape
import Definitions.Def_Foundations_ThresholdBLSShamirDomain

/-! Emit the full augmented Shamir coefficient matrix for the roster and
degree encoded by the first-stage choice, with an explicit validity bit. -/
namespace Foundations.ThresholdBLSShamirTable
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource
open ThresholdBLSShamirDomain SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes
variable (P : Certified.Params)
def powers (n d : ℕ) (i : Fin (n*(d+1))) : F P :=
  let z : Fin n × Fin (d+1) := finProdFinEquiv.symm i
  point P z.1 ^ z.2.val

def packet (w n d : ℕ) : List Bool :=
  if d<n ∧ n<P.val.q then true :: pack w (powers P n d) else []

theorem lengths (N D w : ℕ) : ∀ n≤N,∀ d≤D,(packet P w n d).length≤w*(N*(D+1))+1 := by
  intro n hn d hd
  unfold packet
  split
  · simp only [List.length_cons,pack_length]
    gcongr
  · simp

theorem on_choice (N D B w : ℕ) (c : Choice) (hn : c.n≤N) (hd : c.d≤D) (hb : c.word.length≤B) :
    (ThresholdBLSDimensionTape.machine N D B (packet P w)).run c.word=PMF.pure (packet P w c.n c.d) :=
  ThresholdBLSDimensionTape.run_choice N D B _ _ (lengths P N D w) c hn hd hb

theorem budget (N D B w : ℕ) :
    (ThresholdBLSDimensionTape.machine N D B (packet P w)).cost ≤
      GGMHM.KM*(B+4*(8*(B+1)+2)+ThresholdBLSDimensionTape.size N D (w*(N*(D+1))+1)+2)^2 :=
  ThresholdBLSDimensionTape.cost N D B _ _ (lengths P N D w)

theorem coefficient {n d : ℕ} (i : Fin n) (j : Fin (d+1)) :
    powers P n d (finProdFinEquiv (i,j))=point P i ^ j.val := by simp [powers]

theorem evaluation {n d : ℕ} (hd : d<n) (hn : n<P.val.q) (i : Fin n) (a : F P) (r : Fin d → F P) :
    powers P n d (finProdFinEquiv (i,0))*a+
      ∑ j : Fin d,powers P n d (finProdFinEquiv (i,j.succ))*r j =
      ThresholdBLSShamir.matrix P (params P hd hn) i (a,r) := by
  simp [coefficient,ThresholdBLSShamir.matrix,params]
  rfl

end Foundations.ThresholdBLSShamirTable
