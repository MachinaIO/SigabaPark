import Definitions.Def_Foundations_Yao_AuthRedOrdinary
import Definitions.Def_Foundations_Yao_AuthRedToken

/-! Normalize the hostile token tuple to a complete stream of exactly one
framed token per output. An invalid tuple produces one empty token per output. -/
namespace Foundations.Yao.AuthRedNormalize
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling Cslib GlueP GGMHM ElGamalM
abbrev W := List Bool

noncomputable def tokens (p : Params) (Y : W) := (List.range p.outputs).map (tokAt p Y)

theorem stream (p : Params) (Y : W) : encodeTuple (tokens p Y) =
    if (decodeArgs p.outputs Y).isSome then Y else List.replicate p.outputs false := by
  cases he : decodeArgs p.outputs Y with
  | none =>
    simp only [tokens,tokAt,he,Option.getD_none,List.getD_nil,Option.isSome_none,Bool.false_eq_true,ite_false]
    induction p.outputs with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.map_append,GarblePrep.enc_append,ih,List.replicate_succ']
      simp [tokAt,he,Prog.encodeTuple_cons,Prog.encodeTuple_nil,Turing.MultiTapeTM.frame]
  | some xs =>
    obtain ⟨hl,hr⟩ := decodeArgs_some he
    have hh : (List.range p.outputs).map (tokAt p Y) = xs := by
      apply List.ext_getElem
      · simp [hl]
      · intro i hi hj;simp [tokAt,he,List.getElem?_eq_getElem hj]
    simp [tokens,hh,hr]

def code (n T : ℕ) : Prog 42 := .prim (.copy 0 13) ⨾ AuthRedToken.validate n T ⨾
  .ifBit 41 (nop 13) (putW 13 (List.replicate n false)) ⨾ .prim (.clear 41)

theorem run_code (p : Params) (T : ℕ) (Y : W) (s : Store 42) (hs : s 13 = Y) (h1 : s 1 = [])
    (hy : Y.length ≤ T) :
    let t := run (code p.outputs T) s
    t 13 = encodeTuple (tokens p Y) ∧ t 41 = [] ∧
      ∀ i : Fin 42, i ∉ [0,1,13,41] → t i = s i := by
  let u := Function.update s (0 : Fin 42) Y
  let v := run (AuthRedToken.validate p.outputs T) u
  have h := AuthRedToken.ok p.outputs T u (by simp [u,h1]) (by simpa [u] using hy)
  change v 41 = _ at h
  have keep (i : Fin 42) (a : i ≠ 0) (b : i ≠ 1) (c : i ≠ 41) : v i = s i := by
    rw [show v = run (AuthRedToken.validate p.outputs T) u from rfl,AuthRedToken.preserves _ _ i a b c]
    simp [u,a]
  dsimp only
  rw [code,run_seq,run_prim,show Prim.apply (.copy 0 13) s = u by simp [Prim.apply,u,hs],run_seq]
  change let t := run (.ifBit 41 _ _ ⨾ .prim (.clear 41)) v; t 13 = _ ∧ _
  simp only [run_seq,run_prim,run_ifBit,h,hd,List.headD_cons,stream]
  cases he : (decodeArgs p.outputs Y).isSome <;>
    simp [he,u,Prim.apply,run_putW,keep,hs] <;>
    intro i a b c d <;> simp [a,b,c,d,keep] <;> split <;> simpa [c] using keep i a b d

end Foundations.Yao.AuthRedNormalize
