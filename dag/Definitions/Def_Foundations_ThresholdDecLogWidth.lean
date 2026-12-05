import Definitions.Def_Foundations_ThresholdDecLogClock

/-! # Word-size bounds for the CCA challenge history -/
namespace Foundations.GenericThresholdDecC.Adaptive
open SigabaNeo Cslib
open GenericThresholdSig (Word)

theorem ciphertext_width (b : PKE.Params) (E : Impl PKE.sig) (pk msg c : Word)
    (hc : c ∈ (PKE.enc b E pk msg).support) : c.length≤PKE.cost E := by
  have ht := ElGamalR.length_out1_le E PKE.Alg.enc (PKE.paramsWord b) [pk,msg] c hc
  unfold PKE.cost;omega

theorem ordinary_enc_width (b : PKE.Params) (E : Impl PKE.sig) (bit : Bool) (pk sk q : Word)
    (log : List Word) (y : Word × List Word) (hy : y ∈ (PKE.ccaOracle b E false bit pk sk (PKE.encOp,q) log).support) :
    y.1.length≤PKE.cost E := by
  simp only [PKE.ccaOracle,ite_true,Bool.false_eq_true,false_and,ite_false,PKE.encAnswer] at hy
  split at hy
  · rename_i h
    obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    split at h
    · split at h <;> simp_all only [Option.some.injEq,reduceCtorEq]
      subst_vars
      exact ciphertext_width _ _ _ _ _ hc
    · contradiction
  · rw [PMF.mem_support_pure_iff] at hy;subst y;simp

private theorem batch_width {ι : Type} [DecidableEq ι] (ids : List ι) (j : ι) (a : Word)
    (f : ι → PMF Word) (C : ℕ) (ha : a.length≤C) (hf : ∀ i w,w∈(f i).support → w.length≤C)
    (xs : List Word) (hx : xs∈(ThresholdOracleBatch.batch ids j (PMF.pure a) f).support) :
    xs.length=ids.length ∧ ∀ w ∈ xs,w.length≤C := by
  let g := fun i => if i=j then PMF.pure a else f i
  have h := GenericThresholdSig.seq_valid g (fun _ w => w.length≤C) ids (by
    intro i _ w hw;by_cases eq : i=j
    · have e : w=a := by simpa [g,eq] using hw
      simpa [e] using ha
    · exact hf i w (by simpa [g,eq] using hw)) xs hx
  refine ⟨h.1,?_⟩
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
  have hi' : i < ids.length := by omega
  exact h.2 (ids[i],xs[i]) (List.mem_iff_getElem.mpr ⟨i,by simpa only [List.length_zip,lt_min_iff] using And.intro hi' hi,by simp⟩)

theorem encrypt_width {τ : Type} (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (L : Finset ℕ) (pk m d : Word) (O : Host τ)
    (log : Hybrid.ChallengeLog) (u : τ) (r : Word × Hybrid.ChallengeLog × τ)
    (bounded : ∀ q y,y ∈ (O (PKE.encOp,q) u).support → y.1.length≤PKE.cost E)
    (hr : r ∈ (encrypt p b S E k j L pk m d O log u).support) :
    r.1.length≤p.n*(2*PKE.cost E+1) ∧ ∃ c,c.length≤PKE.cost E ∧ r.2.1=log++[(c,d)] := by
  simp only [encrypt,ThresholdOracleBatch.exchange,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hr
  obtain ⟨w,_,out,⟨a,ha,xs,hx,rfl⟩,rfl⟩ := hr
  have h := batch_width (List.finRange p.n) j a.1 _ _ (bounded _ _ ha)
    (fun i v hv => ciphertext_width b E _ _ v hv) xs hx
  have len : xs.length=p.n := by simpa using h.1
  refine ⟨GenericThresholdDec.tuple_bound xs _ _ len.le h.2,_,?_,rfl⟩
  have lt : j.val<xs.length := by rw [len];exact j.isLt
  rw [List.getD_eq_getElem _ _ lt]
  exact h.2 _ (List.getElem_mem ..)

def record (z : Word × Word) := encodeTuple [z.1,z.2]
def history (log : Hybrid.ChallengeLog) := encodeTuple (log.map record)

theorem history_width (log : Hybrid.ChallengeLog) (T C D : ℕ) (ht : log.length≤T)
    (h : ∀ x ∈ log,x.1.length≤C ∧ x.2.length≤D) :
    (history log).length≤T*(2*(2*C+2*D+2)+1) := by
  apply GenericThresholdDec.tuple_bound _ _ _ (by simpa using ht)
  intro w hw
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
  obtain ⟨hc,hd⟩ := h x hx
  simp [record,GGM.length_encodeTuple'];omega

end Foundations.GenericThresholdDecC.Adaptive
