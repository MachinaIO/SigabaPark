import Definitions.Def_Foundations_ROMHashMachine
import Definitions.Def_Foundations_ROMKDFGuess
import Definitions.Def_Foundations_ROMPRF

/-! # Costed implementations of secret-prefix evaluation and ROM key derivation
Both schemes use the same six-state streaming program. A well-sized table contains only
answers of the output length; every lazy hash call preserves this property. -/
namespace Foundations.ROMHashImpl
open SigabaNeo ROM ROMHashMachine

def Sized (h : ROM.Params) (s : ROM.State) := ∀ e ∈ s.table, e.2.length = h.outLen
theorem sized_empty (h : ROM.Params) : Sized h empty := by simp [Sized,empty]

theorem reply_size (h : ROM.Params) (b : Bool) (w : Word) (s : ROM.State)
    (valid : w.length ≤ h.maxInput) (good : Sized h s) (r : Word × ROM.State)
    (hr : r ∈ (ROM.hash h b w s).support) : r.1.length = h.outLen ∧ Sized h r.2 := by
  cases eq : s.table.lookup w with
  | some y =>
    rw [hash_hit _ _ _ _ _ valid eq,PMF.mem_support_pure_iff] at hr
    subst r
    have mem : (w,y) ∈ s.table := by
      obtain ⟨l₁,l₂,he,_⟩ := List.lookup_eq_some_iff.mp eq
      rw [he]; exact List.mem_append_right _ (List.mem_cons_self ..)
    cases b <;> exact ⟨good _ mem,good⟩
  | none =>
    rw [hash_fresh _ _ _ _ valid eq] at hr
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    have len := Cslib.BitString.length_of_mem_support_uniformList hy
    refine ⟨len,?_⟩
    cases b <;> intro e he <;> rcases List.mem_cons.mp he with rfl | he
    all_goals first | exact len | exact good _ he

noncomputable def impl {Alg : Type} (sig : Alg → AlgSig) (I L : ℕ) : ROM.Impl sig where
  machine _ := machine I L
  deterministic _ _ := deterministic I L

theorem eval_law {Alg : Type} (sig : Alg → AlgSig) (a : Alg) (pw : Word) (xs : List Word)
    (h : ROM.Params) (I : ℕ) (arity : (sig a).outputs.length = 1)
    (bound : (encodeTuple (pw::xs)).length ≤ I) (valid : xs.flatten.length ≤ h.maxInput)
    (s : ROM.State) (good : Sized h s) :
    (impl sig I h.outLen).out1 h a pw xs s = ROM.hash h false xs.flatten s := by
  change (((machine I h.outLen).runWith (fun q => ROM.hash h false q.2)
    (encodeTuple (pw::xs)) s).map (Prod.map (decodeTuple (sig a).outputs.length) id)).bind _ = _
  rw [machine_law (fun q => ROM.hash h false q.2) pw xs I h.outLen bound s
    (fun r hr => (reply_size h false xs.flatten s valid good r hr).1.le), PMF.bind_map, PMF.bind_map]
  conv_rhs => rw [← PMF.bind_pure (ROM.hash h false xs.flatten s)]
  apply congrArg (PMF.bind _)
  funext r
  rw [arity]
  change PMF.pure ((decodeTuple 1 (encodeTuple [r.1])).getD 0 [],r.2) = _
  rw [show decodeTuple 1 (encodeTuple [r.1]) = [r.1] from decodeTuple_encodeTuple [r.1]]
  rfl

def kdfCap (h : ROM.Params) := 2*(ROMKDF.paramsWord h).length + 2*h.maxInput + 2
noncomputable def kdf (h : ROM.Params) := impl ROMKDF.sig (kdfCap h) h.outLen

theorem kdf_law (h : ROM.Params) : ROMKDF.HashLaw h (kdf h) := by
  intro x hx
  have e := eval_law ROMKDF.sig 0 (ROMKDF.paramsWord h) [x] h (kdfCap h) rfl
  simpa [kdf] using e (by simp [encodeTuple,Turing.MultiTapeTM.length_frame,kdfCap]; omega)
    (by simpa using hx) empty (sized_empty h)

def prefixCap (p : PRF.Params) := 2*(PRF.paramsWord p).length + 2*(p.keyLen+p.inLen)+3
noncomputable def secretPrefix (p : PRF.Params) := impl PRF.sig (prefixCap p) p.outLen

theorem prefix_law (p : PRF.Params) (k x : Word) (hk : k.length = p.keyLen) (hx : x.length ≤ p.inLen)
    (s : ROM.State) (good : Sized ⟨p.keyLen+p.inLen,p.outLen⟩ s) :
    (secretPrefix p).out1 ⟨p.keyLen+p.inLen,p.outLen⟩ PRF.Alg.eval (PRF.paramsWord p) [k,x] s =
      ROM.hash ⟨p.keyLen+p.inLen,p.outLen⟩ false (k++x) s := by
  have e := eval_law PRF.sig PRF.Alg.eval (PRF.paramsWord p) [k,x] ⟨p.keyLen+p.inLen,p.outLen⟩
    (prefixCap p) rfl
  simpa [secretPrefix] using e (by simp [encodeTuple,Turing.MultiTapeTM.length_frame,prefixCap,hk]; omega)
    (by simp [hk]; omega) s good

theorem kdf_cost (h : ROM.Params) : ROMKDF.cost (kdf h) = kdfCap h + 2*h.outLen + 1298 := by
  simp [ROMKDF.cost,kdf,ROM.Impl.cost,impl,uniform_cost]
theorem prefix_cost (p : PRF.Params) : ROMPRF.cost (secretPrefix p) =
    prefixCap p + 2*p.outLen + 1298 := by
  simp [ROMPRF.cost,secretPrefix,ROM.Impl.cost,impl,uniform_cost]
end Foundations.ROMHashImpl
