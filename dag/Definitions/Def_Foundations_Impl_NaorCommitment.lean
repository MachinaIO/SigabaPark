import Definitions.Def_Foundations_Commitment
import Definitions.Def_Foundations_Impl_StreamCipher
import Definitions.Def_Foundations_Impl_Lamport

/-!
# Naor's bit commitment and its information-theoretic binding bound

Boneh–Shoup v0.6, §3.12. The receiver's first message is the uniformly random
public setup string. The opening is the sender's seed. For a seed of k bits and
a public string of n bits, the double-opening probability is at most 2^(2k)/2^n
against every adversary, including one which chooses the commitment after seeing
the public string. This bound holds for arbitrary deterministic generators.
-/

namespace Foundations.NaorCommitment
open SigabaNeo Cslib OTP
open scoped ENNReal

def params (sec : ℕ) : Commitment.Params := ⟨sec,{1}⟩

def value (G : List Bool → List Bool) (r : List Bool) (b : Bool) (s : List Bool) :=
  if b then xorWord (G s) r else G s

structure Laws (sec k n : ℕ) (G : List Bool → List Bool) (I : Impl Commitment.sig) : Prop where
  width (s) : s.length = k → (G s).length = n
  setup : Commitment.setup (params sec) I = uniformWord n
  commit (r) (b : Bool) : r.length = n → Commitment.commit (params sec) I r [b] =
    (uniformWord k).map (fun s => (value G r b s,s))
  verify (r c s) (b : Bool) : r.length = n → Commitment.verify (params sec) I r [b] c s =
    PMF.pure (decide (s.length = k ∧ c = value G r b s))

private theorem bit_of_msg {sec : ℕ} {m : List Bool} (hm : Commitment.IsMsg (params sec) m) :
    ∃ b, m = [b] := by
  have h : m.length = 1 := by simpa [Commitment.IsMsg,HasLen,params] using hm
  exact List.length_eq_one_iff.mp h

variable {sec k n : ℕ} {G : List Bool → List Bool} {I : Impl Commitment.sig} (h : Laws sec k n G I)

include h in
theorem correct : Commitment.Correct (params sec) I := by
  intro r m hr hm
  obtain ⟨b,rfl⟩ := bit_of_msg hm
  rw [h.setup] at hr
  have hl := BitString.length_of_mem_support_uniformList hr
  unfold Commitment.openLaw
  rw [h.commit r b hl, PMF.bind_map]
  have e : ((uniformWord k).bind fun s => Commitment.verify (params sec) I r [b] (value G r b s) s) =
      PMF.pure true := by
    calc
      _ = (uniformWord k).bind (fun _ => PMF.pure true) := by
        apply Probability.PMF.bind_congr_on_support
        intro s hs
        simp [h.verify _ _ _ _ hl, BitString.length_of_mem_support_uniformList hs]
      _ = _ := PMF.bind_const _ _
  exact congrArg (fun d : PMF Bool => d true) e |>.trans (PMF.pure_apply_self _)

def bad (k : ℕ) (G : List Bool → List Bool) : Finset (List Bool) :=
  (Finset.univ : Finset ((Fin k → Bool) × (Fin k → Bool))).image
    (fun s => xorWord (G (List.ofFn s.1)) (G (List.ofFn s.2)))

theorem bad_card : (bad k G).card ≤ 2^(2*k) := by
  refine Finset.card_image_le.trans ?_
  simp [two_mul,pow_add]

include h
private theorem bad_of_eq {r s t : List Bool} (hr : r.length = n)
    (hs : s.length = k) (ht : t.length = k) (he : G s = xorWord (G t) r) :
    r ∈ bad k G := by
  have ht' := h.width t ht
  have hxor : xorWord (G s) (G t) = r := by
    rw [he, xorWord_comm (G t) r (ht'.trans hr.symm), xorWord_xorWord_right]
  obtain ⟨a,ha⟩ : ∃ a : Fin k → Bool, List.ofFn a = s :=
    ⟨fun i => s[i.val]'(by omega), List.ext_getElem (by simp [hs]) (by simp)⟩
  obtain ⟨b,hb⟩ : ∃ b : Fin k → Bool, List.ofFn b = t :=
    ⟨fun i => t[i.val]'(by omega), List.ext_getElem (by simp [ht]) (by simp)⟩
  exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_univ _, by simpa [ha,hb] using hxor⟩

private theorem double_bad (r c m t m' t' : List Bool) (hr : r.length = n)
    (hw : true ∈ (Commitment.isDoubleOpening (params sec) I r c m t m' t').support) :
    r ∈ bad k G := by
  unfold Commitment.isDoubleOpening at hw
  split at hw
  · rename_i hv
    obtain ⟨b,rfl⟩ := bit_of_msg hv.1
    obtain ⟨b',rfl⟩ := bit_of_msg hv.2.1
    rw [h.verify _ _ _ _ hr, h.verify _ _ _ _ hr, PMF.pure_bind, PMF.pure_map] at hw
    have hb : b ≠ b' := fun e => hv.2.2 (congrArg (fun z => [z]) e)
    simp only [PMF.support_pure, Set.mem_singleton_iff, eq_comm (a := true),
      Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨ht, hc⟩,ht',hc'⟩ := hw
    cases b <;> cases b'
    · exact (hb rfl).elim
    · exact bad_of_eq h hr ht ht' (hc.symm.trans hc')
    · exact bad_of_eq h hr ht' ht (hc'.symm.trans hc)
    · exact (hb rfl).elim
  · simp at hw

theorem binding_probability (A : Machine) :
    prob (Commitment.bindExp (params sec) I A) (· = true) ≤ (2:ℝ)^(2*k)/2^n := by
  unfold Commitment.bindExp prob
  rw [h.setup]
  have hu := BitString.toOuterMeasure_uniformList_finset_le n (bad k G)
  apply le_trans (ENNReal.toReal_mono (by finiteness) (le_trans ?_ hu))
  · simp only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_pow,
      ENNReal.toReal_ofNat,ENNReal.toReal_natCast]
    have hc : ((bad k G).card : ℝ) ≤ 2^(2*k) := by exact_mod_cast (bad_card (k := k) (G := G))
    simp only [div_eq_mul_inv,one_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  · apply Lamport.toOuterMeasure_bind_le (P := fun r => r ∈ bad k G)
    intro r hr b hb eb
    subst b
    simp only [PMF.mem_support_bind_iff] at hb
    obtain ⟨out,_,hw⟩ := hb
    have hl := BitString.length_of_mem_support_uniformList hr
    split at hw
    · exact double_bad h _ _ _ _ _ _ hl hw
    · simp at hw

theorem binding (hn : sec + 2*k ≤ n) : Commitment.Binding (params sec) I := by
  intro A
  have ha := binding_probability h A
  have hz : (2:ℝ)^sec * 2^(2*k) ≤ 2^n := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hn
  unfold WinBits
  change (2:ℝ)^sec * _ ≤ _
  calc
    _ ≤ (2:ℝ)^sec * (2^(2*k)/2^n) := by gcongr
    _ ≤ 1 := by rw [← mul_div_assoc]; exact (div_le_one (by positivity)).mpr hz
    _ ≤ _ := by exact_mod_cast A.one_le_cost

end Foundations.NaorCommitment
