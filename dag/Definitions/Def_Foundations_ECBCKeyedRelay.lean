import Definitions.Def_Foundations_CBCKeyedBlocks

/-! # ECBC with a compiled zero-IV CBC encoder
The outer oracle is reached by a native reduction. The inner security
assumption concerns typed block-oracle programs with the stated query budget. -/
namespace Foundations.ECBCKeyedRelay
open SigabaNeo Cslib Crypto PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision EncodedPRF
open HashComposeMachineView HashComposeMachineSwitch KeyedMachineCompose
open WordHashEncoder (Domain source target)
open CBCKeyedBlocks (lengths input family)

noncomputable def evaluator (p : Cipher.Params) (c : BlockCipher.Params) (L : ℕ) (G : Machine)
    (k : BitString c.keyLen) := (ANSIRawMachine.inputM (Cipher.paramsWord p) (PRF.funWord k) (L*c.blockLen)).andThenLin
      (HashAuthMachine.decoded (CBCTagMachine.machine p c L G))

def BlockLaw (c : BlockCipher.Params) (G : Machine) (b : BitString c.keyLen → Block c.blockLen → Block c.blockLen) :=
  ∀ k x, G.run (encodeTuple [CBCI.pwB c,PRF.funWord k,PRF.funWord x]) =
    PMF.pure (encodeTuple [PRF.funWord (b k x)])

theorem eval_law (p : Cipher.Params) (c : BlockCipher.Params) (L : ℕ) (G : Machine) (hn : 0<c.blockLen)
    (b : BitString c.keyLen → Block c.blockLen → Block c.blockLen) (hf : BlockLaw c G b)
    (k : BitString c.keyLen) (q : Domain (lengths c.blockLen L)) :
    (evaluator p c L G k).run q.val = PMF.pure (family hn b k q).val := by
  let n := c.blockLen
  let xs := blocks (input hn q)
  have hw (x : W) (hx : x ∈ xs.map PRF.funWord) : x.length=n := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx;exact PRF.funWord_length _
  have hl : (xs.map PRF.funWord).length ≤ L := by
    simp [xs,blocks,CBCKeyedBlocks.input,(CBCKeyedBlocks.info hn q).2.2]
  have fl : (xs.map PRF.funWord).flatten=q.val := CBCKeyedBlocks.flatten hn q
  have bound : q.val.length ≤ L*n := by rw [←fl,CBC.length_flatten_of _ _ hw];gcongr
  let f := fun x : W => PRF.funWord (b k (PRF.wordFun n x))
  have h (x : W) (len : x.length=n) :
      G.run (encodeTuple [CBCI.pwB c,PRF.funWord k,x])=PMF.pure (Turing.MultiTapeTM.frame (f x)) ∧ (f x).length=n := by
    have raw : PRF.funWord (PRF.wordFun n x)=x := by rw [←len,PRF.funWord_wordFun]
    exact ⟨by simpa only [raw,SigabaNeo.Tape.Prog.encodeTuple_single] using hf k (PRF.wordFun n x),PRF.funWord_length _⟩
  have cb := CBCTagMachine.law p c L G (PRF.funWord k) (PRF.funWord_length _) hn f h _ hw hl
  rw [fl] at cb
  rw [evaluator,Machine.run_andThenLin,ANSIRawMachine.input_law _ _ _ _ bound,PMF.pure_bind,
    HashAuthMachine.run_decoded,cb,PMF.pure_map,PRFMAC.dec1_encodeTuple_single]
  have z : PRF.funWord (0 : Block n)=List.replicate n false := by
    change List.ofFn (fun _ : Fin n => false) = _
    simp
  rw [←z]
  exact congrArg PMF.pure (CBCKeyedBlocks.digest n (b k) 0 xs)

noncomputable def encoder {Y : Type} (p : Cipher.Params) (c : BlockCipher.Params) (L T : ℕ) (G : Machine)
    (hn : 0<c.blockLen) (b : BitString c.keyLen → Block c.blockLen → Block c.blockLen) (hf : BlockLaw c G b)
    (out : Y ↪ W) :=
  WordHashEncoder.encoder (lengths c.blockLen L) c.blockLen T out (family hn b) (evaluator p c L G)
    (eval_law p c L G hn b hf)

theorem security {Y : Type} [Fintype Y] [Nonempty Y] (p : Cipher.Params) (c : BlockCipher.Params) (L : ℕ)
    (G : Machine) (hn : 0<c.blockLen) (b : BitString c.keyLen → Block c.blockLen → Block c.blockLen)
    (hf : BlockLaw c G b) (out : Y ↪ W) (A : Machine 1) (x : W) (N bits : ℕ) (sz : ∀ y,(out y).length ≤ N)
    (μ : PMF (BitString c.keyLen)) (F : PMF (Relay.WordLe c.blockLen → Y)) (space : L*A.time < 2^c.blockLen)
    (δ : ℝ) (nonneg : 0 ≤ δ)
    (inner : ∀ a : Tree (Block c.blockLen) (Block c.blockLen), (∀ g,(transcript g a).2.length ≤ (L+1)*A.time) →
      |prob (experiment (PMF.pure a) (μ.map b)) (·=true) - prob (experiment (PMF.pure a)
        (Probability.PMF.uniformOfFintype (Block c.blockLen → Block c.blockLen))) (·=true)| ≤ δ)
    (prf : ∀ R : Machine 1, IndistBits bits R.cost (win (target c.blockLen out) R x F)
      (win (target c.blockLen out) R x (Probability.PMF.uniformOfFintype (Relay.WordLe c.blockLen → Y)))) :
    let lens := lengths c.blockLen L
    let C := source lens out
    |win C A x (composeLaw μ (family hn b) F) - win C A x (Probability.PMF.uniformOfFintype (Domain lens → Y))| ≤
      Real.sqrt ((budget (encoder p c L A.time G hn b hf out) N * A.cost : ℕ)/(2:ℝ)^bits) +
      (δ + (A.time:ℝ)^2*((L+1:ℕ):ℝ)^2/(2*2^c.blockLen) + (A.time.choose 2 : ℝ)/2^c.blockLen) := by
  classical
  let U := Probability.PMF.uniformOfFintype (Relay.WordLe c.blockLen → Y)
  let C := source (lengths c.blockLen L) out
  apply (abs_sub_le _ (win C A x (composeLaw μ (family hn b) U)) _).trans
  apply add_le_add (outer_gap μ _ _ _ A x _ N bits (encoder p c L A.time G hn b hf out) (fun _ => sz) F prf)
  apply switch_on_sets μ _ _ A x _ (by positivity)
  intro S hs
  let e := CBCKeyedBlocks.embed (L:=L) hn
  have z := ECBCSharp.sets (μ.map b) space δ inner (S.image e) (Finset.card_image_le.trans hs)
  unfold prob at z ⊢
  rw [PMF.toOuterMeasure_map_apply] at z
  apply le_trans _ z
  apply ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono ?_)
  intro k bad good
  apply bad
  intro a ha v hv eq
  apply e.injective
  apply good (Finset.mem_image_of_mem e ha) (Finset.mem_image_of_mem e hv)
  have same := congrArg (fun z : Relay.WordLe c.blockLen => PRF.wordFun c.blockLen z.val) eq
  change tag (b k) (input hn a)=tag (b k) (input hn v)
  simpa [family,PRF.wordFun_funWord] using same

end Foundations.ECBCKeyedRelay
