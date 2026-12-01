import Definitions.Def_Foundations_SigmaOrSessionWrite
import Definitions.Def_Foundations_IDSlotWrite

/-! Read a variable-width private OR state and retire that handle on the
same packed bank. The selected position is the unary index on the input
tape, and the old bank can contain any pattern of spent sessions. -/
namespace Foundations.SigmaOrSessionAccess
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot Cascade.PacketRoute Yao.PrepWriter
open SigmaActiveFiveGame
abbrev W := List Bool
noncomputable def blankSlot (N : ℕ) := route N [1,2] (tuple [field N 1,field N 2,lit []])
noncomputable def update (N r : ℕ) := ShamirRoot.seq (blankSlot N) (IDSlotWrite.stage N r)
noncomputable def access (N r : ℕ) := IDHostPacket.pair N (IDHostSelect.stage N r) (update N r)
theorem blank_run (N : ℕ) (a b : W) (h : (encodeTuple [a,b]).length≤N) :
    (blankSlot N).M.run (encodeTuple [a,b])=PMF.pure (encodeTuple [a,b,[]]) := by
  have ha := (field_len [a,b] a (by simp)).trans h
  have hb := (field_len [a,b] b (by simp)).trans h
  rw [blankSlot,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  simp [value_tuple,field,slice,lit,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,ha,hb]
theorem retire (N r j : ℕ) (ss : Bank) (live : j<ss.length) (bound : j≤r)
    (h : (encodeTuple [unary j,pack ss]).length≤N) :
    (access N r).M.run (encodeTuple [unary j,pack ss])=
      PMF.pure (encodeTuple [(ss.map tag).getD j [],pack (ss.set j none)]) := by
  have hi := (field_len [unary j,pack ss] (unary j) (by simp)).trans h
  have hs := (field_len [unary j,pack ss] (pack ss) (by simp)).trans h
  rw [access,IDHostPacket.pair_run _ _ _ _ h,IDHostSelect.law N r _ _ hi hs,PMF.pure_bind,
    update,followed _ _ _ _ (blank_run _ _ _ h),pack,IDSlotWrite.law N r j (ss.map tag) [] bound
      (by simpa using live) (by simpa [unary] using hi) hs (by simp),PMF.pure_map]
  simp [pack,IDHostSelect.framed _ _ _ bound,List.map_set,tag]
end Foundations.SigmaOrSessionAccess
