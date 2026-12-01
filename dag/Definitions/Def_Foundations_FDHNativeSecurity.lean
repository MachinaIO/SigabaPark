import Definitions.Def_Foundations_FDHSignatureImplementation
import Definitions.Def_Foundations_FDHNativeReduction

/-! # Generic TDP full-domain hash in the random-oracle model
At each supported key the TDP acts as the supplied permutation of the full
fixed-width digest domain. All three native signature methods and the
bounded-cache inverter are explicit. The slot loss is the client clock plus
one, including the terminal verification slot. Uniform inverter cost charges
the original client's code, native public TDP evaluation and parameter widths. -/
namespace Foundations.FDHNativeSecurity
open SigabaNeo Cslib ROM FDHSignatureImplementation
noncomputable def action {w : ℕ} (π : Equiv.Perm (BitString w)) (x : Word) :=
  if x.length=w then PRF.funWord (π (PRF.wordFun w x)) else x
private theorem onWord {w : ℕ} (π : Equiv.Perm (BitString w)) (x : BitString w) :
    action π (PRF.funWord x)=PRF.funWord (π x) := by simp [action,PRF.funWord_length,PRF.wordFun_funWord]
private theorem inv {w : ℕ} (π : Equiv.Perm (BitString w)) : Function.LeftInverse (action π.symm) (action π) := by
  intro x
  by_cases hw : x.length=w
  · have wt : PRF.funWord (PRF.wordFun w x)=x := hw ▸ PRF.funWord_wordFun x
    conv_lhs => rw [←wt,onWord,onWord]
    simp [wt]
  · simp [action,hw]
private theorem uniform {w : ℕ} (π : Equiv.Perm (BitString w)) :
    (uniformWord w).map (action π)=uniformWord w := by
  change ((Probability.PMF.uniformOfFintype (BitString w)).map PRF.funWord).map (action π)=_
  rw [PMF.map_comp]
  have eq : action π ∘ PRF.funWord = PRF.funWord ∘ π := funext (onWord π)
  rw [eq,←PMF.map_comp,Probability.PMF.uniformOfFintype_map_equiv]
  rfl

structure FullDomain (h : ROM.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) where
  perm : (Word × Word) → Equiv.Perm (BitString h.outLen)
  sample : ∀ k∈(TDF.keyGen tp t).support,TDF.samp tp t k.1=uniformWord h.outLen
  eval : ∀ k∈(TDF.keyGen tp t).support,∀ x,x.length=h.outLen → TDF.eval tp t k.1 x=PMF.pure (action (perm k) x)
  invert : ∀ k∈(TDF.keyGen tp t).support,∀ y,y.length=h.outLen → TDF.invert tp t k.2 y=PMF.pure (action (perm k).symm y)
theorem bound (h : ROM.Params) (p : Signature.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig)
    (D : FullDomain h tp t) (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) (A : Machine 2) :
    ∃ j : Fin (A.time+1),prob (ROMSignature.forgeExp h p (impl h p tp t) none A) (Signature.Wins p) ≤
      (A.time+1 : ℕ)*TDF.owAdv tp t (FDHNativeInversion.machine ⟨h,p,tp,t,A,j⟩) := by
  exact FDHNativeReduction.reduction h p _ tp t (fun k => action (D.perm k)) (fun k => action (D.perm k).symm) A
    (generated ..) (fun k hk => ⟨signing h p tp t k hk _ room (D.invert k hk),
      verifying h p tp t k hk _ room (D.eval k hk),uniform _,inv _⟩)
    room D.sample (fun k hk x hx => D.eval k hk x (BitString.length_of_mem_support_uniformList hx))

theorem security : ∃ K d : ℕ,∀ (h : ROM.Params) (p : Signature.Params) (tp : TDF.Params)
    (t : SigabaNeo.Impl TDF.sig) (D : FullDomain h tp t)
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) (hard : TDF.OneWay tp t) (A : Machine 2),
    let W := A.cost+(t.machine TDF.Alg.keyGen).cost+(t.machine TDF.Alg.eval).cost+
      (Signature.paramsWord p).length+(TDF.paramsWord tp).length+h.maxInput+h.outLen
    ∃ j : Fin (A.time+1),
      (FDHNativeInversion.machine ⟨h,p,tp,t,A,j⟩).cost≤K*(W+1)^d ∧
      prob (ROMSignature.forgeExp h p (impl h p tp t) none A) (Signature.Wins p)≤
        (A.time+1 : ℕ)*TDF.owAdv tp t (FDHNativeInversion.machine ⟨h,p,tp,t,A,j⟩) ∧
      WinBits tp.secBits ((A.time+1)*(K*(W+1)^d))
        (prob (ROMSignature.forgeExp h p (impl h p tp t) none A) (Signature.Wins p)) := by
  obtain ⟨K,d,total⟩ := FDHNativeInversion.uniform
  refine ⟨K,d,?_⟩
  intro h p tp t D room hard A W
  obtain ⟨j,win⟩ := bound h p tp t D room A
  let a : FDHNativeInversion.Config := ⟨h,p,tp,t,A,j⟩
  let B := FDHNativeInversion.machine a
  have c : B.cost≤K*(W+1)^d := total a
  refine ⟨j,c,win,?_⟩
  have ow : (2:ℝ)^tp.secBits*TDF.owAdv tp t B≤B.cost := hard B
  unfold WinBits
  calc
    _ ≤ (2:ℝ)^tp.secBits*((A.time+1:ℕ)*TDF.owAdv tp t B) := mul_le_mul_of_nonneg_left win (by positivity)
    _ = (A.time+1:ℕ)*((2:ℝ)^tp.secBits*TDF.owAdv tp t B) := by ring
    _ ≤ (A.time+1:ℕ)*(B.cost:ℝ) := mul_le_mul_of_nonneg_left ow (by positivity)
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_left (A.time+1) c
private theorem subtractLoss (s t c : ℕ) (v : ℝ) (bound : WinBits s (t*c) v) (fits : Nat.clog 2 t ≤ s) :
    WinBits (s-Nat.clog 2 t) c v := by
  let l := Nat.clog 2 t
  have split : l+(s-l)=s := Nat.add_sub_of_le fits
  have clock : (t : ℝ)≤(2:ℝ)^l := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) t
  apply le_of_mul_le_mul_left (a := (2:ℝ)^l) _ (by positivity)
  calc
    (2:ℝ)^l*((2:ℝ)^(s-l)*v) = (2:ℝ)^s*v := by rw [←mul_assoc,←pow_add,split]
    _ ≤ (t*c : ℕ) := bound
    _ ≤ (2:ℝ)^l*(c:ℝ) := by push_cast; exact mul_le_mul_of_nonneg_right clock (by positivity)

/-- Boneh–Shoup Theorem 13.3 for a full fixed-width TDP in the random-oracle model.
The concrete native signature game loses at most the ceiling binary logarithm
of the forger clock plus one in security bits at the stated uniform inversion cost. -/
theorem bits : ∃ K d : ℕ,∀ (h : ROM.Params) (p : Signature.Params) (tp : TDF.Params)
    (t : SigabaNeo.Impl TDF.sig) (D : FullDomain h tp t)
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) (hard : TDF.OneWay tp t) (A : Machine 2),
    let W := A.cost+(t.machine TDF.Alg.keyGen).cost+(t.machine TDF.Alg.eval).cost+
      (Signature.paramsWord p).length+(TDF.paramsWord tp).length+h.maxInput+h.outLen
    ∃ j : Fin (A.time+1),
      (FDHNativeInversion.machine ⟨h,p,tp,t,A,j⟩).cost≤K*(W+1)^d ∧
      prob (ROMSignature.forgeExp h p (impl h p tp t) none A) (Signature.Wins p)≤
        (A.time+1 : ℕ)*TDF.owAdv tp t (FDHNativeInversion.machine ⟨h,p,tp,t,A,j⟩) ∧
      WinBits tp.secBits ((A.time+1)*(K*(W+1)^d))
        (prob (ROMSignature.forgeExp h p (impl h p tp t) none A) (Signature.Wins p)) ∧
      (Nat.clog 2 (A.time+1) ≤ tp.secBits → WinBits (tp.secBits-Nat.clog 2 (A.time+1)) (K*(W+1)^d)
        (prob (ROMSignature.forgeExp h p (impl h p tp t) none A) (Signature.Wins p))) := by
  obtain ⟨K,d,cert⟩ := security
  refine ⟨K,d,?_⟩
  intro h p tp t D room hard A W
  obtain ⟨j,c,b,sec⟩ := cert h p tp t D room hard A
  exact ⟨j,c,b,sec,subtractLoss _ _ _ _ sec⟩
end Foundations.FDHNativeSecurity
