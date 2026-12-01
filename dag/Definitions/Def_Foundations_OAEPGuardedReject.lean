import Definitions.Def_Foundations_OAEPMaskRisk
import Definitions.Def_Foundations_OAEPDigestBound

/-! # Rejecting unexposed guarded-OAEP decryption candidates
When the right-mask address is absent, the reconstructed seed is uniform.
It either hits the old seed table or the data-validation digest must match
a fresh uniform prefix. Replacement keeps every oracle update for the
continuation, including entries sampled on rejected requests. -/
namespace Foundations.OAEPGuardedReject
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPMaskingROM OAEPGuardedGame
open scoped ENNReal

noncomputable def finish {α : Type} (f : Format) (v seed : Word) (st : ROM.State)
    (reject : Bool) (next : Option Word × ROM.State → PMF α) :=
  (call (params f.h f.z) false f.z seed st).bind fun a =>
    let m := OAEPData.read f.z f.digest (OTP.xorWord v a.1)
    next (if reject then none else m,a.2)

theorem fresh_seed {α : Type} (f : Format) (v seed : Word) (st : ROM.State)
    (hv : v.length=f.z) (hs : seed.length=f.h) (miss : st.table.lookup (false::seed)=none)
    (next : Option Word × ROM.State → PMF α) :
    CloseTo (finish f v seed st false next) (finish f v seed st true next) ((2:ℝ≥0∞)^f.h)⁻¹ := by
  apply (CloseTo.bind_of_eq_on _ _ _ {a | (OAEPData.read f.z f.digest (OTP.xorWord v a.1)).isSome} ?_).mono
  · exact OAEPDigestBound.fresh_call f seed v st hs hv miss
  · intro a _ ha
    have e : OAEPData.read f.z f.digest (OTP.xorWord v a.1)=none := by
      cases h : OAEPData.read f.z f.digest (OTP.xorWord v a.1) with
      | none => rfl
      | some m => exact False.elim (ha (by simpa [h]))
    simp [e]

theorem fresh_right {α : Type} (f : Format) (t v : Word) (st : ROM.State)
    (ht : t.length=f.h) (hv : v.length=f.z) (miss : st.table.lookup (true::v)=none)
    (next : Option Word × ROM.State → PMF α) :
    CloseTo ((unpad f.h f.z (t,v) st).bind fun a => next (OAEPData.read f.z f.digest a.1.2,a.2))
      ((unpad f.h f.z (t,v) st).bind fun a => next (none,a.2))
      ((st.table.length:ℝ≥0∞)*(1/2^f.h)+((2:ℝ≥0∞)^f.h)⁻¹) := by
  let p := params f.h f.z
  let μ := call p true f.h v st
  let seed := fun a : Word × ROM.State => OTP.xorWord t a.1
  let old := fun a : Word × ROM.State => st.table.lookup (false::seed a)≠none
  let real := fun a : Word × ROM.State => finish f v (seed a) a.2 false next
  let no := fun a : Word × ROM.State => finish f v (seed a) a.2 true next
  let mid := fun a => if old a then no a else real a
  have cap : (code true v).length≤p.maxInput := by simp [p,params,code,hv]
  have uniform : μ.map seed=uniformWord f.h :=
    OAEPFreshChallenge.trunc_shift p true f.h v t st cap miss (le_max_left ..) ht
  have first : CloseTo (μ.bind real) (μ.bind mid) ((st.table.length:ℝ≥0∞)*(1/2^f.h)) := by
    apply OAEPMaskRisk.address μ f.h seed uniform st false
    intro a _ h; simp [mid,old,h]
  have second : CloseTo (μ.bind mid) (μ.bind no) ((2:ℝ≥0∞)^f.h)⁻¹ := by
    apply CloseTo.bind_right
    intro a ha
    by_cases bad : old a
    · simp only [mid,bad,if_true]
      exact (CloseTo.refl _).mono zero_le
    · simp only [mid,bad,if_false]
      have hseed : st.table.lookup (false::seed a)=none := Classical.not_not.mp bad
      have still : a.2.table.lookup (false::seed a)=none := by
        change a∈(call p true f.h v st).support at ha
        rw [OAEPMaskRisk.fresh_eq p true f.h v st cap miss] at ha
        obtain ⟨raw,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
        simpa [OAEPMaskRisk.put,program,record,List.lookup] using hseed
      exact fresh_seed f v (seed a) a.2 hv (by simp [seed,ht]) still next
  simpa [unpad,StateT.bind,StateT.pure,bind,pure,PMF.bind_bind,p,μ,real,no,seed,finish] using first.trans second

end Foundations.OAEPGuardedReject
