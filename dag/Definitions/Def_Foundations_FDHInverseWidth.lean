import Definitions.Def_Foundations_RSAFDHSigningCall
import Definitions.Def_Foundations_FDHReachableGame

/-! # Width of a full-domain signing inverse
The full-domain ROM permutation preserves the uniform word distribution. Its
inverse therefore returns a word of digest width on every supported digest.
An RSA-FDH interval root uses the wider modulus encoding. -/
namespace Foundations.FDHInverseWidth
open SigabaNeo Cslib ROM RSAFDHSigningCall

theorem width (w : ℕ) (f inv : Word → Word)
    (preserves : (uniformWord w).map f = uniformWord w)
    (inverse : Function.LeftInverse inv f) (y : Word) (hy : y.length=w) :
    (inv y).length=w := by
  have mem : y∈(uniformWord w).support := BitString.mem_support_uniformList_iff.mpr hy
  rw [←preserves] at mem
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  rw [inverse x]
  exact BitString.length_of_mem_support_uniformList hx

/-- A native RSA interval signer cannot instantiate the full-domain permutation
inverse, even if the two methods are compared only on the empty ROM table. -/
theorem ordinary (h : ROM.Params) (T L E n d : ℕ) (m : Word) (hm : m.length=T)
    (ad : m.length≤h.maxInput) (hn : n<2^L) (hb : 2^h.outLen<n) (hd : d<2^E)
    (f inv : Word → Word) (preserves : (uniformWord h.outLen).map f = uniformWord h.outLen)
    (inverse : Function.LeftInverse inv f) :
    (RSAFDHSigningCall.ordinary T h.outLen L E n d).runWith
      (fun q => ROM.hash h false q.2) m empty ≠
      (ROM.hash h false m empty).map (Prod.map inv id) := by
  intro eq
  have good : ROMHashImpl.Sized h empty := by simp [ROMHashImpl.Sized,empty]
  rw [ordinaryLaw h T L E n d m empty hm ad good hn hb hd] at eq
  obtain ⟨r,hr⟩ := ((ROM.hash h false m empty).map (Prod.map (root L n d) id)).support_nonempty
  have hs := hr
  rw [eq] at hs
  obtain ⟨⟨x,s⟩,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  obtain ⟨⟨y,t⟩,hy,he⟩ := (PMF.mem_support_map_iff ..).mp hs
  have same : inv y = root L n d x := congrArg Prod.fst he
  have ds := (ROMHashImpl.reply_size h false m empty ad good _ hy).1
  have lens := width h.outLen f inv preserves inverse y ds
  rw [same] at lens
  simp [root] at lens
  rw [lens] at hn
  omega

end Foundations.FDHInverseWidth
