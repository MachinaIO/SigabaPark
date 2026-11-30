import Definitions.Def_Foundations_HMAC_RedHandler
import Definitions.Def_Foundations_GlueP_Bounded

/-! The complete closed machine for a single NMAC key-game query. -/
namespace Foundations.HMAC.RedStep
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.NMAC.Tape Foundations.Cascade.Tape Foundations.GlueP

def digest (s : Setting) (hf : List Bool → List Bool → List Bool) (k : List Bool) :=
  NMAC.nmacFun hf s.chainLen s.fpad k

def wordLen (s : Setting) := s.chainLen+s.chainLen

theorem digest_length (s : Setting) (hf : List Bool → List Bool → List Bool)
    (hp : s.chainLen+s.fpad.length=s.blockLen)
    (hl : ∀ t a : List Bool, t.length=s.chainLen → a.length=s.blockLen → (hf t a).length=s.chainLen)
    (k : List Bool) (hk : k.length=wordLen s) (xs : List (List Bool))
    (hx : PrefixFreePRF.IsInput (inParams s) xs) : (digest s hf k xs).length = s.chainLen := by
  apply hl
  · simp [hk,wordLen]
  · rw [List.length_append,NMAC.length_cascade hf s.chainLen s.blockLen hl xs _ (by simp [hk,wordLen]) hx.2,hp]

noncomputable def evaluator (s : Setting) (b Z : ℕ) (hb : Impl PRF.sig) : Machine :=
  if s.chainLen = 0 then wordMP (MultiTapeTM.frame []) else
    bothM false (baseW b s.chainLen s.blockLen) [] s.fpad s.chainLen s.blockLen s.maxBlocks
      s.chainLen Z (hb.machine PRF.Alg.eval)

theorem eval_run (s : Setting) (b Z : ℕ) (hf : List Bool → List Bool → List Bool) (hb : Impl PRF.sig)
    (hp : s.chainLen+s.fpad.length=s.blockLen) (hB : IsBot s b hf hb)
    (hw : PRF.WellFormed (botParams s b) hb) (hZ : s.chainLen+s.blockLen+s.maxBlocks ≤ Z)
    (k : List Bool) (hk : k.length=wordLen s) (xs : List (List Bool)) (hx : PrefixFreePRF.IsInput (inParams s) xs) :
    (evaluator s b Z hb).run (encodeTuple [[],k,encodeTuple xs]) = PMF.pure (MultiTapeTM.frame (digest s hf k xs)) := by
  have hl := hlen_of_bot s b hf hb hB hw
  unfold evaluator
  split
  · rename_i hz
    have he := digest_length s hf hp hl k hk xs hx
    rw [hz,List.length_eq_zero_iff] at he
    rw [he,run_wordMP]
  · rename_i hz
    apply (run_bothM false _ [] [] s.fpad k s.chainLen s.blockLen s.maxBlocks s.chainLen Z _ hf xs hk rfl (by simp) hp hx.1 hx.2
      (by simp) (by simp) (by omega) (by omega) (by omega) hl (raw_prf b _ _ hb hf hB hw (by omega))).trans
    rfl

def room (s : Setting) (T : ℕ) := 100*(T+s.chainLen+1)

noncomputable def handler (s : Setting) (T : ℕ) (M : Machine) :=
  Carry.carry (RedHandler.prep (inParams s) (room s T)) M (RedHandler.finish (room s T)) (room s T)

private theorem normalized (p : PrefixFreePRF.Params) (q : List Bool) (f : List (List Bool) → List Bool) :
    let ok := NMAC.QueryCheck.accept p q
    ∃ xs, PrefixFreePRF.IsInput p xs ∧ (if ok then q else []) = encodeTuple xs ∧
      (if ok then f xs else []) = RedInput.answer p f q := by
  classical
  dsimp only
  by_cases ha : NMAC.QueryCheck.accept p q = true
  · obtain ⟨xs,hn,hl,hq⟩ := (NMAC.QueryCheck.valid_iff ..).mp ha
    obtain ⟨ys,hy,hv⟩ := (NMAC.QueryCheck.accept_eq ..).mp ha
    have he : decodeBy PrefixFreePRF.tupleEmb q = some xs := by
      rw [hq]
      unfold decodeBy
      split
      · rename_i h
        exact congrArg some (PrefixFreePRF.tupleEmb.injective (Classical.choose_spec h))
      · rename_i h
        exact False.elim (h ⟨xs,rfl⟩)
    rw [he] at hy
    cases hy
    exact ⟨xs,hv,by rw [if_pos ha,hq],by simp [ha,RedInput.answer,he,hv]⟩
  · have hn := fun xs h => ha ((NMAC.QueryCheck.accept_eq p q).2 ⟨xs,h⟩)
    refine ⟨[],⟨by simp,by simp⟩,by simp [ha,encodeTuple_nil],?_⟩
    unfold RedInput.answer
    cases hd : decodeBy PrefixFreePRF.tupleEmb q with
    | none => simp [ha]
    | some xs =>
      have bad : ¬ PrefixFreePRF.IsInput p xs := fun hv => hn xs ⟨hd,hv⟩
      simp [ha,bad]

theorem handler_run (s : Setting) (T : ℕ) (M : Machine) (f : List Bool → List (List Bool) → List Bool)
    (hm : ∀ k : List Bool, k.length = wordLen s → ∀ xs, PrefixFreePRF.IsInput (inParams s) xs →
      M.run (encodeTuple [[],k,encodeTuple xs]) = PMF.pure (MultiTapeTM.frame (f k xs)))
    (hl : ∀ k : List Bool, k.length = wordLen s → ∀ xs, PrefixFreePRF.IsInput (inParams s) xs →
      (f k xs).length = s.chainLen)
    (q k : List Bool) (hq : q.length ≤ T+1) (hk : k.length = wordLen s) :
    (handler s T M).run (encodeTuple [q,k]) =
      PMF.pure (encodeTuple [RedInput.answer (inParams s) (f k) q,k]) := by
  let ok := NMAC.QueryCheck.accept (inParams s) q
  obtain ⟨xs,hx,hq',hy⟩ := normalized (inParams s) q (f k)
  change (if ok then q else []) = encodeTuple xs at hq'
  change (if ok then f k xs else []) = _ at hy
  have harg : RedHandler.arg ok q k = encodeTuple [[],k,encodeTuple xs] := by rw [RedHandler.arg,hq']
  have hf : (RedHandler.flag ok).length ≤ 1 := by cases ok <;> decide
  have hraw : (if ok then q else ([] : List Bool)).length ≤ q.length := by split <;> simp
  have hr := hl k hk xs hx
  unfold wordLen at hk
  rw [handler,Carry.run_carry_tuple _ M _ _ _ (RedHandler.arg ok q k) [RedHandler.flag ok,k]
    (RedHandler.prep_run _ _ _ _ (by unfold RedHandler.cap room;omega)) (by
      simp only [RedHandler.arg,PRFMAC.length_three,List.length_nil,room]; omega),
    harg,hm k hk xs hx,PMF.pure_bind,RedHandler.finish_run _ _ _ _ (by unfold room;omega),hy]

end Foundations.HMAC.RedStep
