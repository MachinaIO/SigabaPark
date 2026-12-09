import Definitions.Def_Foundations_CMACPrefixLoss

/-! Reuse the initial zero-block evaluation inside arbitrary CMAC data paths. -/
namespace Foundations.CMACNormalizedGame
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion
open HashComposeMachineView (W)
def normalize {n : ℕ} (s : Block n) : List (Block n) → List (Block n)
  | a::b::xs => if a=0 then (s+b)::xs else a::b::xs
  | xs => xs

theorem digest {n : ℕ} (g : Block n → Block n) (xs : List (Block n)) :
    cbcMacBlocks g 0 (normalize (g 0) xs)=cbcMacBlocks g 0 xs := by
  rcases xs with _|⟨a,_|⟨b,xs⟩⟩ <;> try rfl
  by_cases h : a=0 <;> simp [normalize,h]

def pack {n L : ℕ} (xs : List (Block n)) (pos : 0<xs.length) (lim : xs.length≤L) : CBCInput n L :=
  ⟨⟨xs.length-1,by omega⟩,fun i => xs[ i.val ]'(by have := i.isLt;dsimp at this;omega)⟩
theorem unpack {n L : ℕ} (xs : List (Block n)) (pos : 0<xs.length) (lim : xs.length≤L) :
    cbcInputBlocks (pack xs pos lim)=xs := by
  apply List.ext_getElem
  · rw [length_cbcInputBlocks];change xs.length-1+1=xs.length;omega
  · intros;apply List.getElem_ofFn ..

def code {n T : ℕ} (hn : 0<n) (r : W) (s : Block n) (q : Relay.WordLe T) : CBCInput n (T/n+1) :=
  let xs := CMACGeneralReduction.data hn r s q.val
  have pos : 0<xs.length := by simp [xs,CMACGeneralReduction.data,DualFinalMask.enc,MaskedLastPrefix.encode]
  have lim := (CMACGeneralReduction.size hn r s q.val).trans (Nat.succ_le_succ (Nat.div_le_div_right q.property))
  pack (normalize s xs) (by
    rcases xs with _|⟨a,_|⟨b,ys⟩⟩ <;> simp_all [normalize] <;> split <;> simp)
    (by change xs.length≤_ at lim;rcases xs with _|⟨a,_|⟨b,ys⟩⟩ <;> simp_all [normalize] <;> split <;> simp_all <;> omega)
def seed (n K : ℕ) : CBCInput n (K+1) := ⟨0,fun _ => 0⟩
theorem actual {n T : ℕ} (hn : 0<n) (r : W) (g : Block n → Block n) (q : Relay.WordLe T) :
    CMACCallerCorrect.tag n hn r (CBCFixedInputs.raw g) q.val n =
      PRF.funWord (cbcMacFinite g (code hn r (cbcMacFinite g (seed n (T/n))) q)) := by
  have s : cbcMacFinite g (seed n (T/n))=g 0 := by simp [seed,cbcMacFinite,cbcInputBlocks,List.ofFn_succ]
  rw [s,CMACGeneralReduction.implemented, CMACGeneralReduction.rawTag,List.take_of_length_le (PRF.funWord_length _).le]
  unfold cbcMacFinite code
  rw [unpack,digest]

def test {n T : ℕ} (hn : 0<n) (r : W) (a : Tree (Relay.WordLe T) (Block n)) :
    Tree (CBCInput n (T/n+1)) (Block n) := .liftBind (seed n (T/n)) fun s => forward (code hn r s) a

theorem smooth {n T : ℕ} (hn : 0<n) (r : W) (a : Tree (Relay.WordLe T) (Block n)) (Q : ℕ)
    (limit : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (CBCInput n (T/n+1) → Block n)
    let t := test hn r a
    |prob U (fun g => (transcript (fun q => PRF.wordFun n
      (CMACCallerCorrect.tag n hn r (CBCFixedInputs.raw g) q.val n)) a).1=true)-
      CMACPrefixLoss.win V t| ≤ ((Q+1:ℕ):ℝ)^2*((T/n+1:ℕ):ℝ)^2/(2*2^n)+CMACPrefixLoss.loss t := by
  let t := test hn r a
  have path (g : CBCInput n (T/n+1) → Block n) : transcript g t =
      ((transcript (g ∘ code hn r (g (seed n (T/n)))) a).1,
       seed n (T/n)::(transcript (g ∘ code hn r (g (seed n (T/n)))) a).2.map (code hn r (g (seed n (T/n))))) := by
    change ((transcript g (forward _ a)).1,_::(transcript g (forward _ a)).2)=_
    rw [forward_trace]
  have h := CMACPrefixLoss.smoothing t (Q+1) (by intro g;rw [path];simpa using Nat.succ_le_succ (limit _))
  dsimp only at *
  unfold CMACPrefixLoss.win at h ⊢
  simp_rw [actual,PRF.wordFun_funWord]
  unfold prob at h ⊢
  rw [PMF.toOuterMeasure_map_apply] at h
  rw [show test hn r a=t from rfl]
  simpa only [path,Set.preimage,Set.mem_setOf_eq,Function.comp_def] using h
end Foundations.CMACNormalizedGame
