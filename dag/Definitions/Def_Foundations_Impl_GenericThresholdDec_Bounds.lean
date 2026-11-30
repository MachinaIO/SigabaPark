import Definitions.Def_Foundations_Impl_GenericThresholdDec_Reconstruct

/-! # Public size bounds for generic threshold decryption -/
namespace Foundations.GenericThresholdDec.Bounds
open SigabaNeo
open GenericThresholdSig (Key Word)

def size (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) :=
  p.n+(ThresholdDec.paramsWord p).length+(PKE.paramsWord b).length+SecretSharing.cost S+PKE.cost E+1

def cap (z : ℕ) := 1000*(z*z+z+1)

theorem msg_le {p : ThresholdDec.Params} {m : Word} (h : ThresholdDec.IsMsg p m) :
    m.length ≤ (ThresholdDec.paramsWord p).length := by
  have h1 := ElGamalM.le_length_encFinset h
  simp [ThresholdDec.paramsWord,GGM.length_encodeTuple']; omega

theorem ad_le {p : ThresholdDec.Params} {d : Word} (h : ThresholdDec.IsAD p d) :
    d.length ≤ (ThresholdDec.paramsWord p).length := by
  have h1 := ElGamalM.le_length_encFinset h
  simp [ThresholdDec.paramsWord,GGM.length_encodeTuple']; omega

theorem keys_le (b : PKE.Params) (E : Impl PKE.sig) {k : Key} (hk : k ∈ (PKE.keyGen b E).support) :
    k.1.length ≤ PKE.cost E ∧ k.2.length ≤ PKE.cost E := by
  have he : PKE.keyGen b E = ((E.machine PKE.Alg.keyGen).run (encodeTuple [PKE.paramsWord b])).map KeyLoop.readKey := by
    simp only [PKE.keyGen,out2,Impl.run,PMF.map_comp]; rfl
  rw [he,PMF.mem_support_map_iff] at hk
  obtain ⟨w,hw,rfl⟩ := hk
  have h := GenericThresholdSig.KeyGenTape.length_read w
  have g := MLoop.length_le_time_of_mem_run _ _ _ hw
  unfold PKE.cost; omega

theorem shares_le (p : ThresholdDec.Params) (S : Impl SecretSharing.sig) (m : Word) {w : Word}
    (hw : w ∈ (SecretSharing.share (Z:=words) (sp p) S m).support) : w.length ≤ SecretSharing.cost S := by
  have h := ElGamalR.length_out1_le S SecretSharing.Alg.share (SecretSharing.paramsWord words (sp p)) [m] w hw
  unfold SecretSharing.cost; omega

theorem component_bounds (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig)
    (pk d shares : Word) {cs : List Word} (hc : cs ∈ (components p b E pk d shares).support) :
    cs.length = p.n ∧ ∀ c ∈ cs, c.length ≤ PKE.cost E := by
  let fs := List.ofFn (fun i : Fin p.n => PKE.enc b E (Threshold.share p.n pk (i+1)) (encodeTuple [d,Threshold.share p.n shares (i+1)]))
  have h := seq_get fs cs hc
  have hlen : fs.length = p.n := by simp [fs]
  refine ⟨h.1.trans hlen,?_⟩
  intro c hc
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hc
  let i : Fin fs.length := ⟨j,by omega⟩
  have hmem := h.2 i
  have e : cs.getD i [] = c := by simp [i,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,he]
  rw [e] at hmem
  have hjn : j < p.n := by omega
  have eqfs : fs[i] = PKE.enc b E (Threshold.share p.n pk (j+1)) (encodeTuple [d,Threshold.share p.n shares (j+1)]) := by
    exact List.getElem_ofFn ..
  rw [eqfs] at hmem
  have ht := ElGamalR.length_out1_le E PKE.Alg.enc (PKE.paramsWord b) _ c hmem
  unfold PKE.cost; omega

theorem keyvec_len (b : PKE.Params) (E : Impl PKE.sig) (ks : List Key) (z : ℕ)
    (hn : ks.length ≤ z) (hc : PKE.cost E ≤ z) (hk : ∀ k ∈ ks, k ∈ (PKE.keyGen b E).support) :
    (pack ks).1.length ≤ z*(2*z+1) := by
  exact (GenericThresholdSig.PackTape.tuple_len Prod.fst ks z (fun k h => (keys_le _ _ (hk k h)).1.trans hc)).trans
    (Nat.mul_le_mul_right _ hn)

theorem sp_len (p : ThresholdDec.Params) :
    (SecretSharing.paramsWord words (sp p)).length ≤ 4*p.n+3 := by
  have ht := p.t_le
  simp [SecretSharing.paramsWord,sp,words,unary,GGM.length_encodeTuple']; omega

end Foundations.GenericThresholdDec.Bounds
