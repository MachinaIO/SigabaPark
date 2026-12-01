import Definitions.Def_Foundations_SealedTagRepeated
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation

/-! Theorem 9.3. Record every admitted ciphertext and its complete pad on
one ideal execution. Project it to the experiment that retains only the
selected signing position; rejected inputs consume no position. -/
namespace Foundations.SealedTagTrials
open Cslib SigabaNeo Probability.PMF SealedTagOneSignature
open scoped ENNReal

structure Full where
  index : ℕ
  msg : W
  tag : W
  iv : W
  pad : W

def keep (j : ℕ) (r : Full) := record (decide (r.index=j)) r.msg r.tag r.iv r.pad
def packet (r : Full) := encodeTuple [r.iv,OTP.xorWord (r.msg++r.tag) r.pad]
theorem packet_eq (j : ℕ) (r : Full) : wire (keep j r)=packet r := rfl

noncomputable def oracle (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n : ℕ)
    (q : Fin 1 × W) (s : List Full) : PMF (W × List Full) :=
  if MAC.IsMsg p q.2 then (uniformOfFintype (BitString v × BitString n)).bind fun z =>
    (MAC.sign p I k q.2).map fun tag =>
      let r : Full := ⟨s.length,q.2,tag,PRF.funWord z.1,PRF.funWord z.2⟩
      (packet r,r::s)
  else PMF.pure ([],s)

theorem step (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ)
    (q : Fin 1 × W) (s : List Full) :
    (oracle p I k v n q s).map (fun z => (z.1,z.2.map (keep j))) =
      localOracle p I k v n t j false q (s.map (keep j)) := by
  unfold oracle localOracle
  split <;> simp only [Bool.false_and,Bool.false_eq_true,ite_false,PMF.map_bind,PMF.map_comp,
    PMF.pure_map,List.map_cons,List.length_map] <;> rfl

theorem projection (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ)
    (A : Machine 1) (w : W) :
    (A.runWith (oracle p I k v n) w []).map (fun z => (z.1,z.2.map (keep j))) =
      A.runWith (localOracle p I k v n t j false) w [] :=
  ProbOracleComp.runWith_map_state _ _ _ (step p I k v n t j) _ []

theorem bounded (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n : ℕ)
    (A : Machine 1) (w : W) (z : W × List Full) (hz : z∈(A.runWith (oracle p I k v n) w []).support) :
    ∀ r∈z.2, r.index<A.time := by
  let inv := fun rem (s : List Full) => s.length+rem≤A.time ∧ ∀ r∈s, r.index<s.length
  have h := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time w).1.run_interpret_invariant
    (oracle p I k v n) inv (by intro r s h;exact ⟨by have := h.1;omega,h.2⟩) (by
      intro rem q s h ans s' hh
      unfold oracle at hh
      split at hh
      · rw [PMF.mem_support_bind_iff] at hh
        obtain ⟨_,_,hh⟩ := hh
        rw [PMF.mem_support_map_iff] at hh
        obtain ⟨_,_,eq⟩ := hh
        cases eq
        refine ⟨by have := h.1;simp only [List.length_cons];omega,?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · simp
        · exact Nat.lt_succ_of_lt (h.2 r hr)
      · rw [PMF.mem_support_pure_iff] at hh
        cases hh
        exact ⟨by have := h.1;omega,h.2⟩) (s:=[]) (by simp [inv])
    z.1 z.2 hz
  exact fun r hr => (h.2 r hr).trans_le (by simpa using h.1)

noncomputable def hit (w : W) (s : List Full) : Option Full :=
  match decodeArgs 2 w with
  | some [iv,_] => s.reverse.find? (fun r => r.iv==iv)
  | _ => none

noncomputable def selected (p : MAC.Params) (I : Impl MAC.sig) (k : W) (n t j : ℕ) (w : W) (s : List Full) :=
  SealedTagRepeated.verify p I k n t w (s.map (keep j))

theorem miss (p : MAC.Params) (I : Impl MAC.sig) (k : W) (n t j : ℕ) (w : W) (s : List Full)
    (h : (hit w s).map Full.index≠some j) : selected p I k n t j w s=PMF.pure false := by
  unfold selected SealedTagRepeated.verify
  split
  next iv u dec =>
    split
    · rfl
    · rw [← List.map_reverse,List.find?_map]
      change (match (s.reverse.find? (fun r => r.iv==iv)).map (keep j) with
        | some r => _
        | none => _) = _
      cases e : s.reverse.find? (fun r => r.iv==iv) with
      | none => rfl
      | some r =>
        have ne : r.index≠j := by simpa [hit,dec,e] using h
        simp [keep,record,ne]
  next => rfl

noncomputable def repeated (p : MAC.Params) (I : Impl MAC.sig) (k : W) (n t : ℕ) (w : W) (s : List Full) :=
  (hit w s).elim (PMF.pure false) (fun r => selected p I k n t r.index w s)

theorem index_bound {w : W} {s : List Full} {r : Full} (h : hit w s=some r) : r∈s := by
  unfold hit at h
  split at h
  · exact List.mem_reverse.mp (List.mem_of_find?_eq_some h)
  · contradiction

theorem sum (p : MAC.Params) (I : Impl MAC.sig) (k : W) (n t T : ℕ) (w : W) (s : List Full)
    (h : ∀ r∈s, r.index<T) :
    repeated p I k n t w s true = ∑ j ∈ Finset.range T, selected p I k n t j w s true := by
  unfold repeated
  cases e : hit w s with
  | none =>
    simp only [Option.elim_none,PMF.pure_apply]
    rw [if_neg (by decide : true ≠ false)]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [miss _ _ _ _ _ _ _ _ (by simp [e])]
    simp
  | some r =>
    rw [Option.elim_some,Finset.sum_eq_single r.index]
    · intro b _ ne
      rw [miss _ _ _ _ _ _ _ _ (by simp [e,Ne.symm ne])]
      simp
    · simp [h r (index_bound e)]

noncomputable def macTrial (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ) (A : Machine 1) (w : W) :=
  (ProbOracleComp.runWith (MAC.signOracle p I k) (forger p v n t j A w) []).bind
    (fun z => MAC.forgeryWins p I k z.2 z.1)

theorem assembly (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ)
    (fits : ∀ m, MAC.IsMsg p m → m.length+t≤n)
    (width : ∀ m, MAC.IsMsg p m → ∀ tag∈(MAC.sign p I k m).support, tag.length=t)
    (A : Machine 1) (w : W) :
    ((A.runWith (oracle p I k v n) w []).bind (fun z => repeated p I k n t z.1 z.2)) true =
      ∑ j ∈ Finset.range A.time, macTrial p I k v n t j A w true := by
  let μ := A.runWith (oracle p I k v n) w []
  have eq (j : ℕ) : (μ.bind fun z => selected p I k n t j z.1 z.2) = macTrial p I k v n t j A w := by
    have hr := (SealedTagRepeated.reduction p I k v n t j fits width A w).2
    rw [← projection p I k v n t j A w,PMF.bind_map] at hr
    exact hr
  simp only [← eq,PMF.bind_apply]
  change RejectionGuess.avg μ _ = ∑ j ∈ Finset.range A.time, RejectionGuess.avg μ _
  rw [← RejectionGuess.avg_sum]
  apply tsum_congr
  intro z
  by_cases hz : z∈μ.support
  · dsimp only
    rw [sum p I k n t A.time z.1 z.2 (bounded p I k v n A w z hz)]
  · have he : μ z=0 := not_ne_iff.mp (by simpa only [PMF.mem_support_iff] using hz)
    simp [he]

end Foundations.SealedTagTrials
