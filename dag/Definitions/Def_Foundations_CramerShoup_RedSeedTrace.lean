import Definitions.Def_Foundations_CramerShoup_RedDecHistory
import Definitions.Def_Foundations_CramerShoup_RedTableRun

/-! # Seed and private memory for a reachable reduction execution -/
namespace Foundations.CSM.SeedTrace
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode QueryState CramerShoup
variable (C : Comp)

abbrev Log := Word × Word

structure Seed where
  α : ℕ
  β : ℕ
  γ : ℕ
  r : Rest
  k : Word

structure Valid (n : Bool) (t : ℕ) (p : Seed) : Prop where
  group : C.P.Valid
  alpha : n = true → p.α < C.P.q
  sampled : p.r ∈ (restLaw C (NumberKit.expSampler C.P.q t)).support
  key : p.k.length ≤ Sz C
  dom : C.pC.msgLens = C.p.msgLens

def Fits (l : Log) := l.1.length ≤ pairLen C ∧ l.2.length ≤ inspectCap C
noncomputable def data (n : Bool) (p : Seed) (l : Log) :=
  if n then nested C p.r p.α p.β p.γ p.k l.1 l.2 else base C p.r p.α p.β p.γ p.k l.1 l.2
noncomputable def pack (n : Bool) (p : Seed) (l : Log) := packet n (data C n p l)
noncomputable def view (p : Seed) := PKE.view C.p (pkWord C p.α p.r)
noncomputable def tag (p : Seed) := zpOf C p.r p.β p.γ
def hist (l : Log) : List Word := if l.2 = [] then [] else [l.2]

theorem empty : Fits C ([],[]) := by simp [Fits]

theorem fits (n : Bool) (t : ℕ) (p : Seed) (l : Log) (v : Valid C n t p) (h : Fits C l) :
    QueryState.Fits C (data C n p l) := by
  have hs := (rest_bounds C v.group t v.sampled).1
  cases n
  · exact base_fits C _ _ _ _ _ _ _ hs v.key h.1 h.2
  · exact nested_fits C _ _ _ _ _ _ _ hs v.key h.1 h.2

theorem tag_eq (n : Bool) (t : ℕ) (p : Seed) (l : Log) (v : Valid C n t p) :
    (data C n p l).tag = tag C p := by
  obtain ⟨_,_,_,a,b,c,d⟩ := rest_bounds C v.group t v.sampled
  cases n
  · rfl
  · exact red_tag C v.group _ _ _ a b c d

theorem fields (n : Bool) (p : Seed) (l : Log) :
    (data C n p l).v = C.P.elt p.β ∧ (data C n p l).w = C.P.elt p.γ ∧
    (data C n p l).key = p.k ∧ (data C n p l).view = view C p ∧
    (data C n p l).witness = l.1 ∧ (data C n p l).replay = l.2 := by
  cases n <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem history (n : Bool) (p : Seed) (l : Log) : EncHistory.history (data C n p l) = hist l := by
  cases n <;> rfl

theorem setup (n : Bool) (t : ℕ) (p : Seed) (l : Log) (v : Valid C n t p) (h : Fits C l) :
    LocalDecrypt.Setup C n (data C n p l) t p.α p.β p.γ p.r := by
  refine ⟨v.group,v.alpha,v.sampled,?_,fits C n t p l v h,(fields C n p l).1,(fields C n p l).2.1,?_,?_,v.dom⟩
  · cases n <;> rfl
  · rintro rfl; rfl
  · rw [tag_eq C n t p l v]; exact length_elt ..

theorem updates (n : Bool) (p : Seed) (l : Log) (z a : Word) :
    {data C n p l with witness := z} = data C n p (z,l.2) ∧
    {data C n p l with replay := a} = data C n p (l.1,a) := by cases n <;> exact ⟨rfl,rfl⟩

theorem fresh (n : Bool) (p : Seed) :
    pack C n p ([],[]) = (if n then Ready.fromSeed C p.r p.α p.β p.γ p.k else Ready.fromBase C p.r p.α p.β p.γ p.k) := by
  cases n <;> rfl

theorem pack_bound (n : Bool) (t : ℕ) (p : Seed) (l : Log) (v : Valid C n t p) (h : Fits C l) :
    (pack C n p l).length < nn C := by
  have hh := QueryState.size C n _ (fits C n t p l v h)
  change (pack C n p l).length ≤ 600*Sz C at hh
  unfold nn Nb; have : 1 ≤ Sz C := by unfold Sz; omega
  omega

theorem hrange (l : Log) (h : Fits C l) : ∀ a ∈ hist l, a.length ≤ inspectCap C := by
  unfold hist; split
  · simp
  · intro a ha; simp at ha; exact ha ▸ h.2

theorem services (n : Bool) (t : ℕ) (p : Seed) (l : Log) (v : Valid C n t p) (h : Fits C l) :
    Service.answer C .view (pack C n p l) = view C p ∧
    Service.answer C .witness (pack C n p l) = l.1 ∧ Service.answer C .discard (pack C n p l) = [] := by
  have hs := (rest_bounds C v.group t v.sampled).1
  have hh := pack_bound C n t p l v h
  obtain ⟨_,_,_,hv,hw,_⟩ := fields C n p l
  have h₁ := Access.private_field n (data C n p l) 1 (by decide) hh.le
  have h₀ := Access.private_field n (data C n p l) 0 (by decide) hh.le
  change Access.get (nn C) 1 (pack C n p l) = (data C n p l).view at h₁
  change Access.get (nn C) 0 (pack C n p l) = (data C n p l).witness at h₀
  refine ⟨?_,?_,rfl⟩
  · change (Access.get _ 1 _).take (redViewLen C) = _
    rw [h₁,hv,List.take_of_length_le (show (view C p).length ≤ redViewLen C from (redView_length C _ _ hs).le)]
  · change (Access.get _ 0 _).take (pairLen C) = _
    rw [h₀,hw,List.take_of_length_le h.1]

end Foundations.CSM.SeedTrace
