import Definitions.Def_Foundations_OneAssociatedGame
import Definitions.Def_Foundations_AssociatedEtMPrivacy

namespace Foundations.OneAssociatedPrivacy
open SigabaNeo OneAssociatedGame AuthenticatedRejection

/-- Sole encryption challenge. The simulator supplies the tag and handles every decryption
request from its public transcript, using the complete ciphertext and AD for replay. -/
noncomputable def router (p : Params) (M : Impl MAC.sig) (km : W)
    (challenge : W → W → PMF W) (q : Fin 2 × W) (cs : History) : PMF (W × History) :=
  if q.1 = 0 then
    match decodeArgs 3 q.2 with
    | some [l,r,d] =>
      if cs = [] ∧ Cipher.IsMsg p.cipher l ∧ Cipher.IsMsg p.cipher r ∧ l.length = r.length ∧ d.length ∈ p.adLens
      then (challenge l r).bind fun c => (MAC.sign p.mac M km (encodeTuple [c,d])).map fun t =>
        let w := encodeTuple [c,t]
        (w,[encodeTuple [w,d]])
      else PMF.pure ([],cs)
    | _ => PMF.pure ([],cs)
  else
    match decodeArgs 2 q.2 with
    | some [_,d] => PMF.pure (if q.2 ∈ cs ∨ d.length ∉ p.adLens then [] else [false],cs)
    | _ => PMF.pure ([],cs)

theorem rejected (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (k : W × W) (w d : W) :
    (OneAssociatedGame.decrypt p E M k w d).map (fun m => if m.head? == some true then [false] else m) =
      PMF.pure [false] := by
  unfold OneAssociatedGame.decrypt
  split
  next c t _ =>
    rw [PMF.map_bind]
    conv_rhs => rw [← PMF.bind_const (MAC.accepts p.mac M k.2 (encodeTuple [c,d]) t) (PMF.pure [false])]
    congr 1
    funext ok
    cases ok
    · simp [PMF.pure_map]
    · simp only [if_true,PMF.map_comp]
      rw [← PMF.map_const]
      congr 1
      funext m
      simp only [Function.comp_apply]
      split <;> rfl
  · simp [PMF.pure_map]

theorem step (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (k : W × W) (b : Bool)
    (q : Fin 2 × W) (cs : History) (f : Bool) :
    ((marked (OneAssociatedGame.oracle p E M b k) true q (cs,f)).map (fun z => (z.1,z.2.1))) =
      router p M k.2 (fun l r => Cipher.enc p.cipher E k.1 (if b then r else l)) q cs := by
  unfold marked OneAssociatedGame.oracle router
  by_cases he : q.1 = 0
  · simp only [he,if_true]
    generalize decodeArgs 3 q.2 = x
    rcases x with _ | xs
    · simp [mark,validReply,he,PMF.pure_map]
    rcases xs with _ | ⟨l,xs⟩
    · simp [mark,validReply,he,PMF.pure_map]
    rcases xs with _ | ⟨r,xs⟩
    · simp [mark,validReply,he,PMF.pure_map]
    rcases xs with _ | ⟨d,xs⟩
    · simp [mark,validReply,he,PMF.pure_map]
    cases xs with
    | cons a as => simp [mark,validReply,he,PMF.pure_map]
    | nil =>
      simp only
      split <;> simp [mark,validReply,he,OneAssociatedGame.encrypt,Function.comp_def,
        PMF.pure_map,PMF.map_comp,PMF.map_bind]
  · simp only [he,if_false]
    generalize decodeArgs 2 q.2 = x
    rcases x with _ | xs
    · simp [mark,validReply,he,PMF.pure_map]
    rcases xs with _ | ⟨w,xs⟩
    · simp [mark,validReply,he,PMF.pure_map]
    rcases xs with _ | ⟨d,xs⟩
    · simp [mark,validReply,he,PMF.pure_map]
    cases xs with
    | cons a as => simp [mark,validReply,he,PMF.pure_map]
    | nil =>
      simp only
      split_ifs
      · simp [PMF.pure_map,mark,validReply,he]
      · have h := congrArg (PMF.map (fun m : W => (m,cs))) (rejected p E M k w d)
        simpa [mark,validReply,he,Function.comp_def,PMF.map_comp,PMF.pure_map] using h

theorem run (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (b : Bool) (A : Machine 2) :
    (OneAssociatedGame.game p E M b true A).map (fun z => (z.1,z.2.1)) =
      (keys p).bind fun k => A.runWith
        (router p M k.2 (fun l r => Cipher.enc p.cipher E k.1 (if b then r else l))) (publicWord p) [] := by
  rw [OneAssociatedGame.game,PMF.map_bind]
  congr 1
  funext k
  apply CSKit.runWith_forget
  exact step p E M k b

end Foundations.OneAssociatedPrivacy
