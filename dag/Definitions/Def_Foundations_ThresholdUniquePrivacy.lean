import Definitions.Def_Foundations_ThresholdSigVariants

/-! Definition 22.10. If valid signatures are unique under a common public
verifier, threshold and ordinary correctness force the same adaptive signing
transcript. Equality of the public-key marginals suffices, including when
the two generators' secret-key spaces and distributions differ. -/
namespace Foundations.ThresholdUniquePrivacy
open SigabaNeo Threshold ThresholdSigVariants
abbrev params (p : ThresholdSig.Params) : Signature.Params := ⟨p.secBits,p.msgLens⟩
def accepts (p : ThresholdSig.Params) (s : Impl Signature.sig) (pk m z : Word) :=
  ∀ a ∈ (Signature.verify (params p) s pk m z).support,a=[true]

open Classical in
noncomputable def uniqueWord (p : ThresholdSig.Params) (s : Impl Signature.sig) (pk m : Word) :=
  if h : ∃ z, accepts p s pk m z then h.choose else []

theorem canonical (p : ThresholdSig.Params) (s : Impl Signature.sig) (pk m z : Word)
    (hu : ∀ a b, accepts p s pk m a → accepts p s pk m b → a=b) (hz : accepts p s pk m z) :
    z=uniqueWord p s pk m := by
  have h : ∃ z, accepts p s pk m z := ⟨_,hz⟩
  rw [uniqueWord,dif_pos h]
  exact hu _ _ hz h.choose_spec

theorem point {α : Type} (μ : PMF α) (a : α) (h : ∀ z ∈ μ.support,z=a) : μ=PMF.pure a := by
  have he := Cslib.Probability.PMF.bind_congr_on_support (p:=μ) (f:=PMF.pure) (g:=fun _ => PMF.pure a)
    (fun z hz => congrArg PMF.pure (h z hz))
  simpa using he

theorem oracle_eq (p : ThresholdSig.Params) (f h : Word → Finset ℕ → PMF Word)
    (he : ∀ m J,ThresholdSig.IsMsg p m → IsIndexSet p.n p.t J → f m J=h m J) :
    signingOracle p f=signingOracle p h := by
  funext q st
  unfold signingOracle
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  rename_i good
  rw [he _ _ good.1 good.2]

theorem equal_games (p : ThresholdSig.Params) (f : Impl ThresholdSig.sig) (s : Impl Signature.sig)
    (ct : ThresholdSig.Correct p f) (cs : Signature.Correct (params p) s)
    (keys : (ThresholdSig.keyGen p f).map Prod.fst=(Signature.keyGen (params p) s).map Prod.fst)
    (shared : ∀ pk m z,ThresholdSig.Accepts p f pk m z → accepts p s pk m z)
    (unique : ∀ pk m a b,ThresholdSig.IsMsg p m → accepts p s pk m a → accepts p s pk m b → a=b)
    (A : Machine 1) : privateGame p f A=ordinaryGame p s A := by
  let F (pk : Word) := A.runWith (signingOracle p (fun m _ => PMF.pure (uniqueWord p s pk m)))
    (encodeTuple [ThresholdSig.paramsWord p,pk]) ()
  have target (pk m z : Word) (hm : ThresholdSig.IsMsg p m) := canonical p s pk m z
    (fun a b => unique pk m a b hm)
  trans ((ThresholdSig.keyGen p f).map Prod.fst).bind F
  · rw [privateGame,PMF.bind_map]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro k hk
    unfold F
    change A.runWith _ _ ()=A.runWith _ _ ()
    apply congrArg (fun O => A.runWith O (encodeTuple [ThresholdSig.paramsWord p,k.1]) ())
    apply oracle_eq
    intro m J hm hj
    apply point
    intro z hz
    obtain ⟨ss,hss,ho'⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨o,ho,hz⟩ := (PMF.mem_support_bind_iff ..).mp ho'
    obtain ⟨y,hy,hacc⟩ := ct k hk m J hm hj ss hss o ho
    have eq : z=y := by simpa [hy] using hz
    exact eq ▸ target _ _ y hm (shared _ _ _ hacc)
  · rw [keys,PMF.bind_map,ordinaryGame]
    symm
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro k hk
    apply congrArg (fun O => A.runWith O (encodeTuple [ThresholdSig.paramsWord p,k.1]) ())
    apply oracle_eq
    intro m _ hm _
    apply point
    intro z hz
    apply target _ _ _ hm
    intro a ha
    have hs : a ∈ (Signature.verifyLaw (params p) s k.1 k.2 m).support :=
      (PMF.mem_support_bind_iff ..).mpr ⟨z,hz,ha⟩
    rw [(PMF.apply_eq_one_iff ..).mp (cs k hk m hm)] at hs
    exact hs

theorem scheme (allow : ThresholdSig.Params → Prop) (f : Impl ThresholdSig.sig) (s : Impl Signature.sig)
    (correct : ∀ p, allow p → ThresholdSig.Correct p f ∧ Signature.Correct (params p) s)
    (keys : ∀ p, allow p → (ThresholdSig.keyGen p f).map Prod.fst=(Signature.keyGen (params p) s).map Prod.fst)
    (shared : ∀ p, allow p → ∀ pk m z, ThresholdSig.Accepts p f pk m z → accepts p s pk m z)
    (unique : ∀ p, allow p → ∀ pk m a b,ThresholdSig.IsMsg p m → accepts p s pk m a → accepts p s pk m b → a=b) :
    privateScheme allow f := by
  refine ⟨s,fun p hp => private_of_equal p f s ?_⟩
  exact equal_games p f s (correct p hp).1 (correct p hp).2 (keys p hp) (shared p hp) (unique p hp)

end Foundations.ThresholdUniquePrivacy
