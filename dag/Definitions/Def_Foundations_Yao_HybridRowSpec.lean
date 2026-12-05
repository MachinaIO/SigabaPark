import Definitions.Def_Foundations_Yao_HybridRow
import Definitions.Def_Foundations_Yao_ReductionPrefix

/-! The actual physical-row payload and its exact execution law, including
the dropped-row branch of the hybrid. -/
namespace Foundations.Yao.HybridRowSpec
open SigabaNeo Garbling HybridRow

def alt {p : Params} {ι κ : ℕ} (v : ℕ → Bool) (j : ℕ) (h : List Bool → List Bool)
    (σ : HR p ι κ) (w : ℕ) (u : Bool) (z : List Bool) : Option (List Bool) :=
  if w = j ∧ u = !v j then some ((h z).take (κ+1))
  else if idl v j w u then some (rfW (rfOf σ w) z) else none

theorem fits {p : Params} {ι κ : ℕ} (v : ℕ → Bool) (j : ℕ) (h : List Bool → List Bool)
    (σ : HR p ι κ) (w : ℕ) (u : Bool) (z : List Bool) : FitsAlt (κ+1) (alt v j h σ w u z) := by
  unfold alt FitsAlt
  split
  · intro m hm; cases hm; exact List.length_take_le ..
  · split
    · intro m hm; cases hm; exact (length_rfW ..).le
    · simp

theorem mask {p : Params} {ι κ : ℕ} (v : ℕ → Bool) (j : ℕ) (h : List Bool → List Bool)
    (σ : HR p ι κ) (w : ℕ) (u : Bool) (z : List Bool) (F : List Bool → List Bool → List Bool) :
    (alt v j h σ w u z).getD ((F (kOf σ.1 w u) z).take (κ+1)) = (maskS F v j h σ w u z).take (κ+1) := by
  by_cases a : w = j ∧ u = !v j <;> cases b : idl v j w u <;> simp [alt,maskS,maskH,a,b,length_rfW]

theorem zero_pad (w : List Bool) (n : ℕ) (h : w.length ≤ n) : xorW w (zerosW n) = w := by
  induction w generalizing n with
  | nil => rfl
  | cons a w ih =>
    cases n with
    | zero => simp at h
    | succ n => simpa [xorW,zerosW,List.replicate_succ] using congrArg (a :: ·) (ih n (by simpa using h))

structure Job where
  ka : List Bool
  kb : List Bool
  za : List Bool
  zb : List Bool
  a : Option (List Bool)
  b : Option (List Bool)
  plain : List Bool

def payload (pw : List Bool) (J : Job) := encodeTuple [encodeTuple [pw,J.ka,J.za],
  encodeTuple [pw,J.kb,J.zb],tag J.a,tag J.b,J.plain]

def job {p : Params} {ι κ : ℕ} (v : ℕ → Bool) (j : ℕ) (h : List Bool → List Bool)
    (σ : HR p ι κ) (t : ℕ) (g : ℕ × ℕ) (a b : Bool) : Job :=
  let w := rd p.inputs t g.1
  let w' := rd p.inputs t g.2
  let u := xor a (rOf σ.1 w)
  let u' := xor b (rOf σ.1 w')
  let z := pt ι t a b false
  let z' := pt ι t a b true
  ⟨kOf σ.1 w u,kOf σ.1 w' u',z,z',alt v j h σ w u z, alt v j h σ w' u' z',
    if idl v j w u || idl v j w' u' then zerosW (κ+1)
    else tokOf (rOf σ.1) (kOf σ.1) (p.inputs+1+t) (!(u && u'))⟩

theorem run {p : Params} {k κ ι : ℕ} {G : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) G F) (v : ℕ → Bool) (j : ℕ) (h : List Bool → List Bool)
    (σ : HR p ι κ) (t : ℕ) (ht : t < p.gates) (g : ℕ × ℕ) (a b : Bool) :
    (machine (G.machine PRF.Alg.eval) k κ ι).run
      (payload (PRF.paramsWord (prfParams k κ ι)) (job v j h σ t g a b)) =
    PMF.pure (Turing.MultiTapeTM.frame (row ι p.inputs t g (rOf σ.1)
      (fun w u z => (maskS F v j h σ w u z).take (κ+1)) (tokOf (rOf σ.1) (kOf σ.1)) (idl v j) a b)) := by
  have hw (i : ℕ) : rd p.inputs t i < nW p := (rd_lt ..).trans (by unfold nW;omega)
  have ho : p.inputs+1+t < nW p := by unfold nW;omega
  let J := job v j h σ t g a b
  have hp : J.plain.length ≤ κ+1 := by
    dsimp [J,job]
    split <;> simp [length_zerosW,tokOf,length_kOf _ ho]
  have hh := HybridRow.run_machine hc J.ka J.kb J.za J.zb J.a J.b J.plain (fits v j h σ _ _ _) (fits v j h σ _ _ _) hp
    (length_kOf _ (hw _) _) (length_kOf _ (hw _) _) (length_pt ..) (length_pt ..)
  apply hh.trans
  simp only [J,job,mask,row]
  split
  · rw [zero_pad]
    rw [length_xorW]
    exact (min_le_left ..).trans (List.length_take_le ..)
  · rfl

end Foundations.Yao.HybridRowSpec
