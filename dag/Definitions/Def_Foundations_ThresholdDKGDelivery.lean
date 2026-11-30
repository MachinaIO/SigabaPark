import Definitions.Def_Foundations_ThresholdDKGBoardView

/-! Recipient execution after the common bulletin board has sealed its dealer proposals.
Deliveries may arrive in different orders, include retransmissions, or include unselected dealers.
Each recipient decrypts and adds exactly its first delivery from each selected dealer. -/
namespace Foundations.ThresholdDKGDelivery
open ThresholdDealerSharing ThresholdFeldmanSharing ThresholdElGamalFull ThresholdDKGExtract
variable {q k N : ℕ} [Fact q.Prime] {G PK SK Coins Ct : Type} [CommGroup G]

def receive (K : Finset (Fin N)) (value : Fin N → ZMod q)
    (s : Finset (Fin N) × ZMod q) (j : Fin N) :=
  if j∈K ∧ j∉s.1 then (insert j s.1,s.2+value j) else s

theorem invariant (K : Finset (Fin N)) (v : Fin N → ZMod q) (xs : List (Fin N))
    (S : Finset (Fin N)) :
    xs.foldl (receive K v) (S,∑ j∈S,v j) =
      let T := S ∪ (K ∩ xs.toFinset)
      (T,∑ j∈T,v j) := by
  induction xs generalizing S with
  | nil => simp
  | cons j xs ih =>
    simp only [List.foldl_cons,List.toFinset_cons]
    by_cases h : j∈K ∧ j∉S
    · rw [receive,if_pos h,add_comm,← Finset.sum_insert h.2,ih]
      apply congrArg (fun T : Finset (Fin N) => (T,∑ j∈T,v j))
      ext a; simp; grind
    · rw [receive,if_neg h,ih]
      apply congrArg (fun T : Finset (Fin N) => (T,∑ j∈T,v j))
      ext a; simp; grind

theorem agreement (g : G) (hg : g^q=1) (inj : Function.Injective (power (q:=q) g))
    (pk : Fin N → PK) (sk : Fin N → SK) (x : Fin N → ZMod q)
    (idx : Fin k → Fin N) (distinct : Function.Injective (x ∘ idx))
    (enc : PK → ZMod q → Coins → Ct) (dec : SK → Ct → ZMod q)
    (correct : ∀ i a r,dec (sk i) (enc (pk i) a r)=a)
    (K : Finset (Fin N)) (board : Fin N → Proposal N k G Ct)
    (accepted : ∀ j∈K,relation g pk x enc (board j))
    (inGroup : ∀ j∈K,∀ l,∃ a : ZMod q,(board j).commitment l=power g a)
    (deliver : Fin N → List (Fin N)) (complete : ∀ i,K⊆(deliver i).toFinset) :
    let coeff := fun j => extract x idx (sk ∘ idx) dec (board j)
    (∀ j∈K,(board j).commitment=commit g (coeff j)) ∧
    ∀ i, (deliver i).foldl (receive K (fun j => dec (sk i) ((board j).ciphertext i))) (∅,0) =
      (K,share (∑ j∈K,coeff j) (x i)) := by
  intro coeff
  have com (j) (hj : j∈K) := (reconstruct g hg inj pk x idx distinct (sk ∘ idx) enc dec
    (fun t => correct (idx t)) (board j) (accepted j hj) (inGroup j hj)).1
  refine ⟨com,?_⟩
  intro i
  have hv (j) (hj : j∈K) : dec (sk i) ((board j).ciphertext i)=share (coeff j) (x i) := by
    have h := accepted_decrypt g pk x enc dec (sk i) i (correct i) (board j) (accepted j hj)
    rw [com j hj] at h
    exact (accepts_iff g hg inj _ _ _).mp h
  have h := invariant K (fun j => dec (sk i) ((board j).ciphertext i)) (deliver i) ∅
  simp only [Finset.sum_empty,Finset.empty_union,Finset.inter_eq_left.mpr (complete i)] at h
  rw [h]
  congr 1
  rw [Finset.sum_congr rfl hv]
  simp only [share,Finset.sum_apply,Finset.sum_mul]
  exact Finset.sum_comm

end Foundations.ThresholdDKGDelivery
