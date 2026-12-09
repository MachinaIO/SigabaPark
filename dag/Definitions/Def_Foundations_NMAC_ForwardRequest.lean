import Definitions.Def_Foundations_NMAC_ForwardCheck
import Definitions.Def_Foundations_NMAC_ForwardPack
import Definitions.Def_Foundations_Cascade_Cost
import Definitions.Def_Foundations_GlueP_Bounded

/-! # The closed keyed request transformer for the NMAC outer PRF hop -/
namespace Foundations.NMAC.Forward
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Cascade.Tape
open Foundations.Carry

noncomputable def core (s k n m : ℕ) (f : Impl PRF.sig) : Machine :=
  if k = 0 then GlueP.wordMP (MultiTapeTM.frame [])
  else Cascade.Tape.machine (baseW s k n) (bound (baseW s k n) [] k n m) m (f.machine PRF.Alg.eval)

theorem run_core (s k n m : ℕ) (f : Impl PRF.sig) (F : List Bool → List Bool → List Bool)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (a : List Bool) (xs : List (List Bool)) (ha : a.length = k) (hm : xs.length ≤ m)
    (hn : ∀ x ∈ xs, x.length = n) :
    (core s k n m f).run (encodeTuple [[],a,encodeTuple xs]) =
      PMF.pure (MultiTapeTM.frame (cascade F a xs)) := by
  have hf := length_of_computes _ _ _ hc hw rfl
  rw [core]
  split <;> rename_i h
  · have he := length_cascade F k n hf xs a ha hn
    rw [h,List.length_eq_zero_iff] at he
    rw [GlueP.run_wordMP,he]
  · exact Cascade.Tape.run_machine _ _ _ _ _ _ F hf (raw_prf s k n f F hc hw (by omega)) _ _ ha hm hn

noncomputable def hostWord (p : PrefixFreePRF.Params) (pad : List Bool)
    (F : List Bool → List Bool → List Bool) (a q : List Bool) :=
  HMAC.RedInput.answer p (hashH pad F a) q

def budget (k T : ℕ) := 20*(k+T+1)

noncomputable def transform (s k n m : ℕ) (pad : List Bool) (f : Impl PRF.sig) (T : ℕ) :=
  let B := budget k T
  (keyMachine k B).andThenLin
    (carry (checkMachine n m B) (core s k n m f) (packMachine pad T B) B)

private theorem call (s k n m : ℕ) (pad : List Bool) (f : Impl PRF.sig) (F)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (T : ℕ) (q a : List Bool) (hq : q.length ≤ T) (ha : a.length = k)
    (xs : List (List Bool)) (hm : xs.length ≤ m) (hn : ∀ x ∈ xs, x.length = n)
    (flag : List Bool) (hflag : flag.length ≤ 1)
    (hmsg : (encodeTuple xs).length ≤ T)
    (he : checked q a (QueryCheck.valid n m q) = encodeTuple [encodeTuple [[],a,encodeTuple xs],a,flag]) :
    (carry (checkMachine n m (budget k T)) (core s k n m f) (packMachine pad T (budget k T))
      (budget k T)).run (encodeTuple [q,a]) = PMF.pure
      (encodeTuple [ComparePhase.request (if flag = [] then cascade F a xs ++ pad else []) T,
        encodeKey (some a)]) := by
  have hl := length_cascade F k n (length_of_computes _ _ _ hc hw rfl) xs a ha hn
  rw [run_carry_tuple _ _ _ _ _ (encodeTuple [[],a,encodeTuple xs]) [a,flag]
    (by rw [run_checkMachine,he]; rw [PRFMAC.length_two,budget]; omega)
    (by simp only [PRFMAC.length_three,List.length_nil,budget]; omega),
    run_core _ _ _ _ _ _ hc hw _ _ ha hm hn,PMF.pure_bind,run_packMachine]
  rw [PRFMAC.length_three,length_frame,budget]
  omega

theorem run_transform (s k n m s' : ℕ) (pad : List Bool) (f : Impl PRF.sig) (F)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (T : ℕ) (q : List Bool) (st : Option (List Bool)) (hq : q.length ≤ T) (hg : good k st) :
    (transform s k n m pad f T).run (encodeTuple [q,encodeKey st]) =
      (keys k st).map fun a =>
        encodeTuple [ComparePhase.request (hostWord (pN s k n m s') pad F a q) T,encodeKey (some a)] := by
  classical
  have hk : (encodeKey st).length ≤ 2*k+1 := by
    cases st with
    | none => simp [encodeKey]
    | some a => change a.length = k at hg; simp [encodeKey,length_frame,hg]
  rw [transform,Machine.run_andThenLin,run_keyMachine _ _ _ _ hg (by unfold budget; omega)
    (by rw [PRFMAC.length_two,budget]; omega),PMF.bind_map,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  have hlen : a.length = k := by
    cases st with
    | none => exact BitString.length_of_mem_support_uniformList ha
    | some t => rw [keys,PMF.mem_support_pure_iff] at ha; subst a; exact hg
  cases hv : QueryCheck.valid n m q with
  | true =>
    obtain ⟨xs,hm,hn,rfl⟩ := (QueryCheck.valid_iff ..).mp hv
    have hd : decodeBy PrefixFreePRF.tupleEmb (encodeTuple xs) = some xs := by
      unfold decodeBy
      split
      · rename_i h; exact congrArg some (PrefixFreePRF.tupleEmb.injective (Classical.choose_spec h))
      · rename_i h; exact False.elim (h ⟨xs,rfl⟩)
    have hi : PrefixFreePRF.IsInput (pN s k n m s') xs := ⟨hm,hn⟩
    simpa [hostWord,HMAC.RedInput.answer,hd,hi,hashH,Function.comp_def] using
      call s k n m pad f F hc hw T (encodeTuple xs) a hq hlen xs hm hn [] (by decide) hq
        (by simp [hv,checked])
  | false =>
    have hno : ¬ ∃ xs, decodeBy PrefixFreePRF.tupleEmb q = some xs ∧ PrefixFreePRF.IsInput (pN s k n m s') xs := by
      intro h
      have hh := (QueryCheck.accept_eq (pN s k n m s') q).mpr h
      change QueryCheck.valid n m q = true at hh
      simp [hv] at hh
    have hout : hostWord (pN s k n m s') pad F a q = [] := by
      unfold hostWord HMAC.RedInput.answer
      split
      · rfl
      · rename_i xs hd
        exact if_neg (fun hv => hno ⟨xs,hd,hv⟩)
    simpa [hout,Function.comp_def] using call s k n m pad f F hc hw T q a hq hlen [] (by simp)
      (by simp) [true] (by decide) (by simp [encodeTuple_nil]) (by simp [hv,checked,encodeTuple_nil])

end Foundations.NMAC.Forward
