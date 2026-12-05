import Definitions.Def_Foundations_BlockTupleTape
import Definitions.Def_Foundations_EncryptedPrefixSharp

/-! # Encrypted extendable PRF with an instantiated native encoder (Theorem 6.5)
The raw word is partitioned and reframed before invoking the given prefix-free
implementation. The inner bound uses one common-suffix machine. -/
namespace Foundations.ExtendableKeyedRelay
open SigabaNeo Cslib PrefixFreePRF HashExtensionBlock HashExtensionPair EncryptedPrefixBound
open HashComposeMachineView HashComposeMachineSwitch KeyedMachineCompose
open WordHashEncoder (Domain source target)
open CBCKeyedBlocks (lengths)

def msg (p : Params) (L : ℕ) (hn : 0<p.blockLen) := BlockTupleTape.embed p.blockLen L hn

theorem valid (p : Params) (L : ℕ) (hn : 0<p.blockLen) (lt : L<p.maxBlocks)
    (q : Domain (lengths p.blockLen L)) : admissible p (msg p L hn q) := by
  obtain ⟨_,hw,hl⟩ := CBCKeyedBlocks.info hn q
  exact ⟨⟨hl.trans lt.le,hw⟩,hl.trans_lt lt⟩

noncomputable def evaluator (p : Params) (I : Impl PRF.sig) (L : ℕ) (k : Key p) :=
  (BlockTupleTape.machine p.blockLen L).andThenLin
    ((ANSIRawMachine.inputM (paramsWord p) (PRF.funWord k) ((2*p.blockLen+1)*L)).andThenLin
      (HashAuthMachine.decoded (I.machine PRF.Alg.eval)))

noncomputable def family (p : Params) (I : Impl PRF.sig) (L : ℕ) (hn : 0<p.blockLen)
    (k : Key p) (q : Domain (lengths p.blockLen L)) : Relay.WordLe p.outLen :=
  ⟨PRF.funWord (inner p I (msg p L hn) k q),(PRF.funWord_length _).le⟩

theorem eval_law (p : Params) (I : Impl PRF.sig) (L : ℕ) (hn : 0<p.blockLen) (lt : L<p.maxBlocks)
    (hw : WellFormed p I) (k : Key p) (q : Domain (lengths p.blockLen L)) :
    (evaluator p I L k).run q.val = PMF.pure (family p I L hn k q).val := by
  let xs := msg p L hn q
  have info := CBCKeyedBlocks.info hn q
  have bound : (encodeTuple xs).length ≤ (2*p.blockLen+1)*L := by
    rw [Glue.length_encodeTuple_eq xs p.blockLen info.2.1]
    rw [Nat.mul_comm xs.length];exact Nat.mul_le_mul_left _ info.2.2
  have he := (pure_eval p I (PRF.funWord k) xs).choose_spec
  change eval p I (PRF.funWord k) xs=PMF.pure (value p I (PRF.funWord k) xs) at he
  have width := hw _ xs (PRF.funWord_length _) (valid p L hn lt q).1 (value p I (PRF.funWord k) xs) (by rw [he];simp)
  unfold PrefixFreePRF.eval PRF.evalWith at he
  rw [Glue.out1_eq_map _ _ rfl] at he
  rw [evaluator,Machine.run_andThenLin,BlockTupleTape.law _ _ hn q,PMF.pure_bind,Machine.run_andThenLin]
  change ((ANSIRawMachine.inputM _ _ _).run (encodeTuple xs)).bind _=_
  rw [ANSIRawMachine.input_law _ _ _ _ bound,PMF.pure_bind,HashAuthMachine.run_decoded,he]
  change PMF.pure (value p I _ xs)=PMF.pure (PRF.funWord (PRF.wordFun p.outLen (value p I _ xs)))
  rw [←width,PRF.funWord_wordFun]

noncomputable def encoder {Y : Type} (p : Params) (I : Impl PRF.sig) (L T : ℕ) (hn : 0<p.blockLen)
    (lt : L<p.maxBlocks) (hw : WellFormed p I) (out : Y ↪ List Bool) :=
  WordHashEncoder.encoder (lengths p.blockLen L) p.outLen T out (family p I L hn) (evaluator p I L)
    (eval_law p I L hn lt hw)

theorem security {Y : Type} [Fintype Y] [Nonempty Y] (p : Params) (I : Impl PRF.sig) (L : ℕ)
    (hn : 0<p.blockLen) (lt : L<p.maxBlocks) (hw : WellFormed p I) (hs : PrefixFreeSecure p I)
    (he : extendable p I) (out : Y ↪ List Bool) (A : Machine 1) (x : List Bool) (N bits : ℕ) (sz : ∀ y,(out y).length ≤ N)
    (space : L*A.time < 2^p.blockLen) (F : PMF (Relay.WordLe p.outLen → Y))
    (prf : ∀ R : Machine 1, IndistBits bits R.cost (win (target p.outLen out) R x F)
      (win (target p.outLen out) R x (Probability.PMF.uniformOfFintype (Relay.WordLe p.outLen → Y)))) :
    let C := source (lengths p.blockLen L) out
    let μ := Probability.PMF.uniformOfFintype (Key p)
    |win C A x (composeLaw μ (family p I L hn) F) - win C A x (Probability.PMF.uniformOfFintype (Domain (lengths p.blockLen L) → Y))| ≤
      Real.sqrt ((budget (encoder p I L A.time hn lt hw out) N * A.cost : ℕ)/(2:ℝ)^bits) +
      CommonSuffixMixture.error p (msg p L hn) A.time := by
  let μ := Probability.PMF.uniformOfFintype (Key p)
  let U := Probability.PMF.uniformOfFintype (Relay.WordLe p.outLen → Y)
  let C := source (lengths p.blockLen L) out
  apply (abs_sub_le _ (win C A x (composeLaw μ (family p I L hn) U)) _).trans
  apply add_le_add (outer_gap μ _ _ _ A x _ N bits (encoder p I L A.time hn lt hw out) (fun _ => sz) F prf)
  apply switch_on_sets μ _ _ A x _ (by unfold CommonSuffixMixture.error; positivity)
  intro S size
  apply le_trans _ (EncryptedPrefixSharp.bad p I (msg p L hn) (valid p L hn lt) hw hs he L A.time
    (fun q => (CBCKeyedBlocks.info hn q).2.2) space S size)
  apply Signature.prob_mono
  intro k bad good
  apply bad
  intro a ha b hb eq
  apply good ha hb
  have z := congrArg (fun w : Relay.WordLe p.outLen => PRF.wordFun p.outLen w.val) eq
  simpa only [family,PRF.wordFun_funWord] using z

end Foundations.ExtendableKeyedRelay
