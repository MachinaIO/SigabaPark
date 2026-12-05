import Definitions.Def_Foundations_OAEPGuard
import Definitions.Def_Foundations_Impl_OTP
import Definitions.Def_Foundations_ROMDomain
import CslibFrontier.Probability.BitString

/-! # OAEP masking and guarded unmasking with one shared random oracle
Figure 12.7 uses two hash widths. Prefix-distinct inputs and truncation
implement them with the common raw width. The randomized first block and
formatted data block are recovered in reverse order. The outer validity
check runs before either hash in decryption. -/
namespace Foundations.OAEPMaskingROM
open SigabaNeo ROM Cslib Probability.PMF
abbrev Pair := Word × Word
def params (h z : ℕ) : ROM.Params := ⟨max h z+1,max h z⟩
def code (tag : Bool) (w : Word) := tag::w
noncomputable def call (p : ROM.Params) (tag : Bool) (n : ℕ) (w : Word) : ROM.Game Word := fun s =>
  (ROM.hash p false (code tag w) s).map fun v => (v.1.take n,v.2)

theorem fresh (p : ROM.Params) (tag : Bool) (w : Word) (n : ℕ) (s : ROM.State)
    (bound : (code tag w).length≤p.maxInput) (unused : s.table.lookup (code tag w)=none)
    (width : n≤p.outLen) : (call p tag n w s).map Prod.fst = uniformWord n := by
  rw [call,hash_fresh _ _ _ _ bound unused,PMF.map_comp,PMF.map_comp]
  exact BitString.uniformList_take width

theorem hit (p : ROM.Params) (tag : Bool) (w v : Word) (n : ℕ) (s : ROM.State)
    (bound : (code tag w).length≤p.maxInput) (hv : s.table.lookup (code tag w)=some v) :
    call p tag n w s=PMF.pure (v.take n,record false s (code tag w)) := by
  rw [call,hash_hit _ _ _ _ _ bound hv,PMF.pure_map]

def mask (H W : Word → Word) (r z : Word) : Pair :=
  let v := OTP.xorWord z (W r)
  (OTP.xorWord r (H v),v)
def unmask (H W : Word → Word) (c : Pair) : Pair :=
  let r := OTP.xorWord c.1 (H c.2)
  (r,OTP.xorWord c.2 (W r))

theorem inverse (H W : Word → Word) (r z : Word) : unmask H W (mask H W r z)=(r,z) := by
  simp [mask,unmask,OTP.xorWord_xorWord_right]

noncomputable def pad (h z : ℕ) (r data : Word) : ROM.Game Pair := do
  let w ← call (params h z) false z r
  let v := OTP.xorWord data w
  let a ← call (params h z) true h v
  return (OTP.xorWord r a,v)

noncomputable def unpad (h z : ℕ) (c : Pair) : ROM.Game Pair := do
  let a ← call (params h z) true h c.2
  let r := OTP.xorWord c.1 a
  let w ← call (params h z) false z r
  return (r,OTP.xorWord c.2 w)

/-- For every supported call, its raw binding is present and every other
binding survives. The statement also covers existing bindings. -/
private theorem binding (p : ROM.Params) (b : Bool) (n : ℕ) (w : Word) (s : ROM.State)
    (hb : (code b w).length ≤ p.maxInput) (v : Word × ROM.State) (hv : v∈(call p b n w s).support) :
    (∃ raw,v.2.table.lookup (code b w)=some raw ∧ v.1=raw.take n) ∧
    ∀ k a,s.table.lookup k=some a → v.2.table.lookup k=some a := by
  cases old : s.table.lookup (code b w) with
  | some raw =>
    rw [hit _ _ _ _ _ _ hb old,PMF.mem_support_pure_iff] at hv
    subst v;exact ⟨⟨raw,old,rfl⟩,fun _ _ h => h⟩
  | none =>
    rw [call,hash_fresh _ _ _ _ hb old,PMF.map_comp] at hv
    obtain ⟨raw,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
    constructor
    · exact ⟨raw,by simp [program,record,List.lookup],rfl⟩
    · intro k a ha
      have ne : k≠code b w := by rintro rfl;simp [old] at ha
      simpa [program,record,List.lookup,beq_eq_false_iff_ne.mpr ne] using ha

theorem roundtrip (h z : ℕ) (r data : Word) (hr : r.length=h) (hz : data.length=z)
    (s : ROM.State) (out : Pair × ROM.State) (ho : out∈(pad h z r data s).support) :
    (unpad h z out.1 out.2).map Prod.fst = PMF.pure (r,data) := by
  change out∈((call _ false z r s).bind fun a => (call _ true h (OTP.xorWord data a.1) a.2).bind
    fun b => PMF.pure ((OTP.xorWord r b.1,OTP.xorWord data a.1),b.2)).support at ho
  obtain ⟨a,ha,ho⟩ := (PMF.mem_support_bind_iff ..).mp ho
  obtain ⟨b,hb,ho⟩ := (PMF.mem_support_bind_iff ..).mp ho
  rw [PMF.mem_support_pure_iff] at ho;subst out
  let v := OTP.xorWord data a.1
  have br : (code false r).length≤(params h z).maxInput := by simp [code,params,hr]
  have bv : (code true v).length≤(params h z).maxInput := by simp [code,params,v,hz]
  obtain ⟨⟨raw,hw,aw⟩,_⟩ := binding _ _ _ _ _ br a ha
  obtain ⟨⟨key,hk,bk⟩,keep⟩ := binding _ _ _ _ _ bv b hb
  have hw' := keep _ _ hw
  change ((call _ true h v b.2).bind fun k =>
    (call _ false z (OTP.xorWord (OTP.xorWord r b.1) k.1) k.2).bind
      fun w => PMF.pure ( (OTP.xorWord (OTP.xorWord r b.1) k.1,OTP.xorWord v w.1),w.2)).map Prod.fst = _
  rw [hit _ _ _ key _ _ bv hk,PMF.pure_bind]
  simp only [←bk,OTP.xorWord_xorWord_right]
  rw [hit _ _ _ raw _ _ br (show (record false b.2 (code true v)).table.lookup _=_ from hw'),PMF.pure_bind,PMF.pure_map]
  simp [v,←aw,OTP.xorWord_xorWord_right]

end Foundations.OAEPMaskingROM
