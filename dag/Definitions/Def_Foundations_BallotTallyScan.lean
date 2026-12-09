import Definitions.Def_Foundations_BallotTallyRange

/-! Streaming integer tally decoder. The group accumulator starts at zero;
an unsuccessful comparison advances it by one group addition. -/
namespace Foundations.BallotTallyScan
structure Count where
  tally : Option ℕ
  additions : ℕ
  comparisons : ℕ
deriving DecidableEq

def scan {G : Type} [AddCommGroup G] [DecidableEq G] (g want : G) (k : ℕ) (acc : G) : ℕ → Count
  | 0 => ⟨if acc=want then some k else none,0,1⟩
  | n+1 =>
    if acc=want then ⟨some k,0,1⟩ else
    let next := scan g want (k+1) (acc+g) n
    ⟨next.tally,next.additions+1,next.comparisons+1⟩

private theorem steps {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (k j n : ℕ)
    (left : j≤n) (fit : k+j<addOrderOf g) :
    scan g ((k+j) • g) k (k • g) n=⟨some (k+j),j,j+1⟩ := by
  induction j generalizing k n with
  | zero => cases n <;> simp [scan]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have ne : k • g ≠ (k+(j+1)) • g := by
        intro e
        have h := nsmul_injOn_Iio_addOrderOf (x:=g) (show k<addOrderOf g by omega) fit e
        omega
      rw [scan,if_neg ne,←succ_nsmul]
      rw [show k+(j+1)=(k+1)+j by omega,ih (k+1) n (by omega) (by omega)]

theorem costed_tally {G : Type} [AddCommGroup G] [DecidableEq G] {q n : ℕ}
    [Fact q.Prime] [Module (ZMod q) G] (g : G) (ord : addOrderOf g=q) (small : n<q)
    (sk : ZMod q) (v e : Fin n → G) (r : Fin n → ZMod q) (vote : Fin n → Bool)
    (valid : ∀ i, ElGamalStatementSigma.opens g (r i) (if vote i then g else 0) (sk • g,v i,e i)) :
    let k := ∑ i,(vote i).toNat
    scan g ((∑ i,e i)-sk • (∑ i,v i)) 0 0 n=⟨some k,k,k+1⟩ := by
  let k := ∑ i,(vote i).toNat
  have hk : k≤n := by
    calc
      k ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun i _ => by cases vote i <;> decide
      _ = n := by simp
  rw [FiatShamirROMVoteBits.tally g sk v e r vote valid]
  simpa [k] using steps g 0 k n hk (by omega)
end Foundations.BallotTallyScan
