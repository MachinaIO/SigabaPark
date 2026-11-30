import Definitions.Def_Foundations_NonceHashHybrid
import Definitions.Def_Foundations_HashComposeMachineView

/-! # A nonce-respecting typed program for every word machine
Invalid requests and previously used nonces receive the empty reply locally.
The program logs the actual signed triples for the final native forgery check. -/
namespace Foundations.NonceWordFilter
open SigabaNeo Cslib
abbrev W := List Bool
abbrev Args (p : NonceMAC.Params) := {m : W // NonceMAC.IsMsg p m} × {v : W // NonceMAC.IsNonce p v}
abbrev WordProgram := ProbOracleComp (fun _ : Fin 1 × W => W) W
abbrev Signed := List NonceMAC.Triple

noncomputable def parse (p : NonceMAC.Params) (w : W) (s : Signed) : Option (Args p) :=
  match decodeArgs 2 w with
  | some [m,v] => if h : NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v ∧ v ∉ s.map (·.2.2) then
      some (⟨m,h.1⟩,⟨v,h.2.1⟩) else none
  | _ => none

def entry {p : NonceMAC.Params} (q : Args p) (w : W) : NonceMAC.Triple := (q.1.val,w,q.2.val)

noncomputable def adapt {p : NonceMAC.Params} {Y : Type} (enc : Y → W) :
    WordProgram → Signed → ProbOracleComp (fun _ : Args p => Y) (W × Signed)
  | .pure w,s => .pure (w,s)
  | .liftBind (.inl n) cont,s => .liftBind (.inl n) fun i => adapt enc (cont i) s
  | .liftBind (.inr q) cont,s =>
    match parse p q.2 s with
    | none => adapt enc (cont []) s
    | some v => .liftBind (.inr v) fun t => adapt enc (cont (enc t)) (s ++ [entry v (enc t)])

theorem projects {Y : Type} (p : NonceMAC.Params) (I : Impl NonceMAC.sig) (k : W)
    (enc : Y → W) (f : Args p → Y) (correct : ∀ v : Args p,
      NonceMAC.sign p I k v.1.val v.2.val = PMF.pure (enc (f v))) (q : Fin 1 × W) (s : Signed) :
    NonceMAC.signOracle p I k q s = PMF.pure (match parse p q.2 s with
      | none => ([],s) | some v => (enc (f v),s ++ [entry v (enc (f v))])) := by
  unfold parse NonceMAC.signOracle
  cases h : decodeArgs 2 q.2 with
  | none => rfl
  | some xs =>
    cases xs with
    | nil => rfl
    | cons m xs =>
      cases xs with
      | nil => rfl
      | cons v xs =>
        cases xs with
        | cons => rfl
        | nil =>
          dsimp only
          by_cases hv : NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v ∧ v ∉ s.map (·.2.2)
          · rw [if_pos hv,dif_pos hv,correct (⟨m,hv.1⟩,⟨v,hv.2.1⟩),PMF.pure_map];rfl
          · rw [if_neg hv,dif_neg hv]

noncomputable def evaluate {p : NonceMAC.Params} {Y α : Type} (f : Args p → Y)
    (a : ProbOracleComp (fun _ : Args p => Y) α) :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun x => PMF.pure (f x))) a

theorem exact_run {Y : Type} (p : NonceMAC.Params) (I : Impl NonceMAC.sig) (k : W)
    (enc : Y → W) (f : Args p → Y) (correct : ∀ v : Args p,
      NonceMAC.sign p I k v.1.val v.2.val = PMF.pure (enc (f v))) (a : WordProgram) (s : Signed) :
    ProbOracleComp.runWith (NonceMAC.signOracle p I k) a s = evaluate f (adapt enc a s) := by
  induction a using ProbOracleComp.induction generalizing s with
  | pure w => rfl
  | sample_bind n cont ih =>
    rw [ProbOracleComp.runWith_sample_bind]
    simp only [ProbComp.eval_unifFin]
    exact congrArg (PMF.bind _) (funext fun i => ih i s)
  | query_bind q cont ih =>
      change ((NonceMAC.signOracle p I k q s).bind fun z =>
        ProbOracleComp.runWith _ (cont z.1) z.2) = _
      change _ = evaluate f (adapt enc (.liftBind (.inr q) cont) s)
      rw [projects p I k enc f correct,PMF.pure_bind]
      cases h : parse p q.2 s with
      | none => simpa only [adapt,h] using ih [] s
      | some v =>
        simp only [adapt,h]
        change _ = ((PMF.pure (f v)).bind _)
        rw [PMF.pure_bind]
        exact ih _ _

theorem fresh {p : NonceMAC.Params} {w : W} {s : Signed} {v : Args p} (h : parse p w s = some v) :
    v.2.val ∉ s.map (·.2.2) := by
  unfold parse at h
  split at h
  · split at h
    · rename_i ok
      cases h
      exact ok.2.2
    · contradiction
  · contradiction

theorem queries {p : NonceMAC.Params} {Y : Type} (enc : Y → W) (a : WordProgram) (s : Signed)
    (T : ℕ) (h : a.IsQueryBounded T) : (adapt (p:=p) enc a s).IsQueryBounded T := by
  induction a generalizing s T with
  | pure w => exact .pure _ _
  | liftBind op cont ih =>
    rw [ProbOracleComp.IsQueryBounded,OracleComp.IsCostBounded.liftBind_iff] at h
    cases op with
    | inl n =>
      exact (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨h.1,fun i => ih i _ _ (h.2 i)⟩
    | inr q =>
      simp only [adapt]
      split
      · exact (ih [] s _ (h.2 [])).mono (Nat.sub_le ..)
      · exact (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨h.1,fun y => ih (enc y) _ _ (h.2 _)⟩

end Foundations.NonceWordFilter
