import Definitions.Def_Foundations_GrayMixedSeed
import Definitions.Def_Foundations_GrayAlignedWire

/-! The mixed one-key checksum game on serialized messages, including the empty word. -/
namespace Foundations.GrayMixedWire
open SigabaNeo Cslib Tape EncodedPRF PrefixCBCExpansion GrayParallelMAC HashIndexedXor
open GrayChecksumGame (digest)
open GrayPaddedRisk (Mixed key)
open GrayMixedSeed (inner outer)

theorem marker {n : ℕ} (hn : 0<n) (u : {w : List Bool // w.length<n}) :
    PRF.wordFun n (pad n u.val) ≠ (0 : Block n) := by
  have size : (pad n u.val).length=n := by simp [pad_len hn,Nat.div_eq_of_lt u.property]
  have inv : PRF.funWord (PRF.wordFun n (pad n u.val))=pad n u.val := by
    have undo (w : List Bool) (h : w.length=n) : PRF.funWord (PRF.wordFun n w)=w := by
      rw [←h,PRF.funWord_wordFun]
    exact undo _ size
  have bits : PRF.funWord (0 : Block n)=List.replicate n false := by
    apply List.ext_getElem <;> simp [PRF.funWord] <;> intros <;> rfl
  have np : n-1+1=n := by omega
  have p : pad n u.val=(u.val++[true])++List.replicate (n-(u.val++[true]).length) false := by
    simp only [pad,Nat.div_eq_of_lt u.property,Nat.zero_add,Nat.mul_one,Prog.padW,np]
    apply Prog.takeD_of_le
    simp;exact u.property
  intro h
  rw [h,bits,p] at inv
  have mem : true∈List.replicate n false := by rw [inv];simp
  simpa using mem

def wire {n T : ℕ} (hn : 0<n) (q : Relay.WordLe T) : Mixed n (T/n) :=
  let p := CMACRawParts.readParts n hn q.val
  let z := StandardMACPadding.classes hn p
  ⟨(z.1,(GrayAlignedWire.occupied (fun i : Fin p.1.length => p.1[i]),z.2.2)),by
    dsimp only
    rcases p with ⟨xs,b|u⟩
    · exact Or.inl rfl
    · exact Or.inr (marker hn u)⟩

theorem evaluated {n T : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K)
    (hn : 0<n) (q : Relay.WordLe T) (g : Block n → Block n) :
    outer e X g (key (inner e g) (wire hn q)) = GrayParallelMAC.tag e X hn g q.val := by
  let p := CMACRawParts.readParts n hn q.val
  have hm : p.1.length≤T/n := (Nat.le_div_iff_mul_le hn).mpr ((CMACGeneralReduction.prefix_size hn q.val).trans q.property)
  let b := fun i : Fin p.1.length => p.1[i]
  have list : List.ofFn b=p.1 := List.ofFn_getElem ..
  have masks := GrayAlignedWire.blocks e (g 0) 1 _ b
  rw [list] at masks
  simp only [outer,key,wire,GrayParallelMAC.tag,ending,digest,sumHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  change g (if (StandardMACPadding.classes hn p).1 then _ else _) = g (_+((maskedBlocks e (g 0) 1 p.1).map g).sum)
  rw [masks,List.map_ofFn,List.sum_ofFn,GrayAlignedWire.cells hm b,Finset.sum_map]
  cases hh : (StandardMACPadding.classes hn p).1 <;>
    simp [hh,GrayAlignedWire.entry_apply,GrayMixedSeed.inner,Nat.add_comm,Function.comp_def,add_comm,add_assoc,add_left_comm]
open HashComposeTrace
theorem rawRisk {n T : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K)
    (hn : 0<n) (last : Fin (2^n)) (hl : T/n<last.val) (mask : e (gray n last.val)=X⁻¹)
    (a : Tree (Relay.WordLe T) (Block n)) (Q : ℕ) (bound : ∀ f,(transcript f a).2.length≤Q) :
    prob (Probability.PMF.uniformOfFintype (Block n → Block n))
      (fun g => ∃ q ∈ (transcript (fun q : Relay.WordLe T => GrayParallelMAC.tag e X hn g q.val) a).2,
        key (GrayMixedSeed.inner e g) (wire hn q)=(false,0)) ≤
      ((((T/n+1)*Q+1).choose 2 : ℝ)+((Q+1).choose 2:ℝ))/2^n := by
  let emb := wire (T:=T) hn
  have path (f : Mixed n (T/n) → Block n) :
      (record f (forward emb a)).2.map Prod.fst=(transcript (f ∘ emb) a).2.map emb :=
    (congrArg Prod.snd (erases f (forward emb a))).trans (congrArg Prod.snd (forward_trace emb f a))
  have cap (f : Mixed n (T/n) → Block n) : (record f (forward emb a)).2.length≤Q := by
    simpa using (congrArg List.length (path f)).trans_le (by simpa using bound (f ∘ emb))
  have h := GrayMixedSeed.actual e X last hl mask (forward emb a) Q cap
  have event (g : Block n → Block n) :
      GrayMixedMonitor.marked (GrayMixedSeed.inner e g) (record (outer e X g ∘ key (GrayMixedSeed.inner e g)) (forward emb a)) ↔
      ∃ q ∈ (transcript (fun q : Relay.WordLe T => GrayParallelMAC.tag e X hn g q.val) a).2,
        key (GrayMixedSeed.inner e g) (wire hn q)=(false,0) := by
    unfold GrayMixedMonitor.marked
    rw [path]
    have eq : (outer e X g ∘ key (GrayMixedSeed.inner e g)) ∘ emb =
        fun q : Relay.WordLe T => GrayParallelMAC.tag e X hn g q.val := funext (fun q => evaluated e X hn q g)
    rw [eq]
    constructor
    · rintro ⟨m,hm,hk⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
      exact ⟨q,hq,hk⟩
    · rintro ⟨q,hq,hk⟩
      exact ⟨emb q,List.mem_map.mpr ⟨q,hq,rfl⟩,hk⟩
  simp_rw [event] at h
  exact h
end Foundations.GrayMixedWire
