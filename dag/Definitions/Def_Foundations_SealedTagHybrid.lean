import Definitions.Def_Foundations_Impl_StreamCipher
import Definitions.Def_Foundations_MAC

/-! Theorem 9.3, Games 3 and 4. In the ideal-pad game only the selected
tag will be needed to check a forgery. The challenge history retains that
tag and the entire transcript. All other tags can be replaced by zeroes. -/
namespace Foundations.SealedTagHybrid
open SigabaNeo Cslib
abbrev W := List Bool
structure Seen where
  message : W
  iv : W
  payload : W
  selectedTag : Option W

def record (keep : Bool) (m iv t u : W) (seen : List Seen) : W × List Seen :=
  (encodeTuple [iv,u],⟨m,iv,u,if keep then some t else none⟩ :: seen)

noncomputable def oracle (p : MAC.Params) (I : Impl MAC.sig) (key : W)
    (ivBits tagBits pick : ℕ) (replace : Bool) :
    Fin 1 × W → StateT (List Seen) PMF W := fun q seen =>
  let m := q.2
  if MAC.IsMsg p m then
    let keep := decide (seen.length = pick)
    let tags := if replace && !keep then PMF.pure (List.replicate tagBits false) else MAC.sign p I key m
    tags.bind fun t => (uniformWord ivBits).bind fun iv =>
      (uniformWord (m.length+tagBits)).map fun pad => record keep m iv t (OTP.xorWord (m++t) pad) seen
  else PMF.pure ([],seen)

theorem hidden (m iv t : W) (n : ℕ) (ht : t.length = n) (seen : List Seen) :
    (uniformWord (m.length+n)).map (fun pad => record false m iv t (OTP.xorWord (m++t) pad) seen) =
      (uniformWord (m.length+n)).map (fun u => record false m iv [] u seen) := by
  have h := StreamCipher.uniformWord_bind_xorWord (m.length+n) (m++t) (by simp [ht])
  change ((uniformWord _).bind (PMF.pure ∘ (fun pad => OTP.xorWord (m++t) pad))) = _ at h
  rw [PMF.bind_pure_comp,List.length_append,ht] at h
  exact (PMF.map_comp _ _ _).symm.trans (congrArg (PMF.map (fun u => record false m iv [] u seen)) h)

theorem same (p : MAC.Params) (I : Impl MAC.sig) (key : W) (ivBits tagBits pick : ℕ)
    (hlen : ∀ m, MAC.IsMsg p m → ∀ t ∈ (MAC.sign p I key m).support, t.length = tagBits) :
    oracle p I key ivBits tagBits pick false = oracle p I key ivBits tagBits pick true := by
  funext q seen
  by_cases hm : MAC.IsMsg p q.2
  · by_cases hp : seen.length = pick
    · simp [oracle,hm,hp]
    · simp only [oracle,hm,if_true,decide_eq_false hp,Bool.not_false,Bool.and_true,
        Bool.false_eq_true,if_false,PMF.pure_bind]
      have he (t : W) (ht : t.length = tagBits) :
          ((uniformWord ivBits).bind fun iv => (uniformWord (q.2.length+tagBits)).map fun pad =>
            record false q.2 iv t (OTP.xorWord (q.2++t) pad) seen) =
          ((uniformWord ivBits).bind fun iv => (uniformWord (q.2.length+tagBits)).map fun u =>
            record false q.2 iv [] u seen) := by
        congr 1; funext iv; exact hidden _ _ _ _ ht _
      rw [he _ (List.length_replicate ..)]
      rw [← PMF.bind_const (MAC.sign p I key q.2) ((uniformWord ivBits).bind fun iv =>
        (uniformWord (q.2.length+tagBits)).map fun u => record false q.2 iv [] u seen)]
      exact Probability.PMF.bind_congr_on_support _ _ _ (fun t ht => he t (hlen _ hm _ ht))
  · simp [oracle,hm]

end Foundations.SealedTagHybrid
