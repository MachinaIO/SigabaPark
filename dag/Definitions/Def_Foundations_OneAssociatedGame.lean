import Definitions.Def_Foundations_AuthenticatedRejection
import Definitions.Def_Foundations_MAC

/-! Section 9.6. The one-time challenge authenticates the associated data
together with the ciphertext. The replay restriction applies to the ordered
pair of complete ciphertext and associated data. -/
namespace Foundations.OneAssociatedGame
open SigabaNeo AuthenticatedRejection
abbrev W := List Bool

structure Params where
  cipher : Cipher.Params
  mac : MAC.Params
  adLens : Finset ℕ

def publicWord (p : Params) := encodeTuple [Cipher.paramsWord p.cipher,MAC.paramsWord p.mac,encFinset p.adLens]
noncomputable def keys (p : Params) : PMF (W × W) :=
  (uniformWord p.cipher.keyLen).bind fun ke => (uniformWord p.mac.keyLen).map (fun km => (ke,km))

noncomputable def encrypt (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (k : W × W) (m d : W) :=
  (Cipher.enc p.cipher E k.1 m).bind fun c =>
    (MAC.sign p.mac M k.2 (encodeTuple [c,d])).map fun t => encodeTuple [c,t]

noncomputable def decrypt (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (k : W × W) (w d : W) :
    PMF W := match decodeArgs 2 w with
  | some [c,t] =>
    (MAC.accepts p.mac M k.2 (encodeTuple [c,d]) t).bind fun ok =>
      if ok then (Cipher.dec p.cipher E k.1 c).map fun m =>
        if Cipher.IsMsg p.cipher m then true :: m else [false]
      else PMF.pure [false]
  | _ => PMF.pure [false]

noncomputable def oracle (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (b : Bool) (k : W × W) :
    Fin 2 × W → StateT History PMF W := fun q cs =>
  if q.1 = 0 then
    match decodeArgs 3 q.2 with
    | some [l,r,d] =>
      if cs = [] ∧ Cipher.IsMsg p.cipher l ∧ Cipher.IsMsg p.cipher r ∧ l.length = r.length ∧ d.length ∈ p.adLens
      then (encrypt p E M k (if b then r else l) d).map fun w => (w,[encodeTuple [w,d]])
      else PMF.pure ([],cs)
    | _ => PMF.pure ([],cs)
  else
    match decodeArgs 2 q.2 with
    | some [w,d] =>
      if q.2 ∈ cs ∨ d.length ∉ p.adLens then PMF.pure ([],cs)
      else (decrypt p E M k w d).map fun m => (m,cs)
    | _ => PMF.pure ([],cs)

noncomputable def real (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (b : Bool) (A : Machine 2) :=
  (keys p).bind fun k => A.runWith (oracle p E M b k) (publicWord p) []

noncomputable def marked (O : Fin 2 × W → StateT History PMF W) (reject : Bool)
    (q : Fin 2 × W) (s : History × Bool) := (O q s.1).map (mark reject s.2 q)
noncomputable def game (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (b reject : Bool) (A : Machine 2) :=
  (keys p).bind fun k => A.runWith (marked (oracle p E M b k) reject) (publicWord p) ([],false)

theorem hop (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (b : Bool) (A : Machine 2) :
    |outputsOne (real p E M b A) - outputsOne (game p E M b true A)| ≤
      prob (game p E M b true A) (fun y => y.2.2 = true) := by
  have hp : (game p E M b false A).map (fun y => (y.1,y.2.1)) = real p E M b A := by
    rw [game,PMF.map_bind,real]; congr 1; funext k
    apply CSKit.runWith_forget
    intro q s f
    simp [marked,mark,PMF.map_comp,Function.comp_def]
    exact PMF.map_id _
  rw [← hp,outputsOne,prob,PMF.toOuterMeasure_map_apply]
  apply CSKit.close_of_agree
  intro y hy
  have hz : y.2.2 = false := by simpa using hy
  unfold game
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro k
  let O := oracle p E M b k
  have mono (r : Bool) (q : Fin 2 × W) (s : History) :
      ∀ z ∈ (marked O r q (s,true)).support, z.2.2 = true := by
    intro z h; unfold marked at h; rw [PMF.support_map] at h; obtain ⟨u,_,rfl⟩ := h
    simp [mark]
  have agree (q : Fin 2 × W) (s : History) (z : W × History × Bool) (h : z.2.2 = false) :
      marked O false q (s,false) z = marked O true q (s,false) z := by
    classical
    simp only [marked,PMF.map_apply]
    apply tsum_congr
    intro x
    cases hv : validReply q x.1 with
    | false => simp [mark,hv]
    | true =>
      have ne (r : Bool) : z ≠ mark r false q x := by intro e; rw [e] at h; simp [mark,hv] at h
      simp [ne]
  rw [Machine.runWith,Machine.runWith,CSKit.runWith_until_bad _ _ (mono false) (mono true) agree _ _ y hz]

end Foundations.OneAssociatedGame
