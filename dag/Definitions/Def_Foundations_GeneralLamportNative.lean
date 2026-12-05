import Definitions.Def_Foundations_GeneralLamportVerifyCost

/-! Generalized Lamport signatures (Boneh–Shoup §14.2.1, p. 587) as one native
signature implementation. The public index strings are distinct, the message
encoder is charged at its machine cost, and its nonempty and containment-free
conditions apply to the declared message space. The fallback reference message
also witnesses that the space is inhabited. -/
namespace Foundations.GeneralLamport.Native
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing

structure Config where
  q : Signature.Params
  v : ℕ
  m0 : W
  m0_valid : Signature.IsMsg q m0
  bounded : ∀ m,Signature.IsMsg q m → m.length≤v
  p : PRF.Params
  I : Impl PRF.sig
  ids : List W
  distinct : ids.Nodup
  inputs : ∀ x∈ids,x.length=p.inLen
  E : Machine
  P : W → Finset (Fin ids.length)
  encoder : Encoding q ids.length P E
  level : ℕ
  g : Impl IterOneWay.sig
  f : W → W
  computes : Lamport.Computes (Lamport.owParams level p.outLen) g f
  images : ∀ x : W,x.length=p.outLen → (f x).length=p.outLen
  F : W → W → W
  evaluates : ∀ k : W,k.length=p.keyLen → ∀ x∈ids,PRF.eval p I k x=PMF.pure (F k x)
  words : ∀ k : W,k.length=p.keyLen → ∀ x∈ids,(F k x).length=p.outLen

namespace Config
def resources (a : Config) : Resources :=
  ⟨Signature.paramsWord a.q,a.level,a.v,a.p,a.I,a.ids.length,a.E,a.g.machine IterOneWay.Alg.eval⟩
def entries (a : Config) (k : W) := a.ids.map (a.F k)
def publicKey (a : Config) (k : W) := encodeTuple ((a.entries k).map a.f)
def signature (a : Config) (k m : W) := encodeTuple (select (mask (a.P m)) (a.entries k))
def targets (a : Config) (ys : List W) (m : W) := select (mask (a.P m)) ys

noncomputable def impl (a : Config) : Impl Signature.sig where
  machine i := if i=Signature.Alg.keyGen then generator (2*(Signature.paramsWord a.q).length+1)
      a.level a.p a.I a.ids (a.g.machine IterOneWay.Alg.eval)
    else if i=Signature.Alg.sign then signer (Signature.paramsWord a.q) a.v a.p a.I a.ids a.E
    else Verify.verifier (Signature.paramsWord a.q) a.m0 (a.f (VerifyPack.fill a.p.outLen)) a.v
      a.p.outLen a.ids.length a.level a.E (a.g.machine IterOneWay.Alg.eval)
  deterministic i hi := by
    have h1 : i≠Signature.Alg.keyGen := by rintro rfl;simp [Signature.sig,Signature.Alg.keyGen] at hi
    have h2 : i≠Signature.Alg.sign := by rintro rfl;simp [Signature.sig,Signature.Alg.keyGen,Signature.Alg.sign] at hi
    simp only [h1,h2,ite_false]
    exact Verify.deterministic _ _ _ _ _ _ _ _ _ a.encoder.deterministic (a.g.deterministic _ rfl)

theorem keyGen (a : Config) : Signature.keyGen a.q a.impl =
    (uniformWord a.p.keyLen).map (fun k => (a.publicKey k,k)) := by
  unfold Signature.keyGen
  rw [Lamport.out2_eq_map _ _ (by simp [Signature.sig])]
  simp only [impl,ite_true]
  rw [generator_run _ _ _ _ _ _ a.f a.F a.computes a.images a.inputs a.evaluates a.words _
    (by simp [encodeTuple_single]),PMF.map_comp]
  congr 1
  funext k
  simp [Function.comp_def,publicKey,entries,Lamport.decodeTuple_two]

theorem sign (a : Config) (k m : W) (hk : k.length=a.p.keyLen) (hm : Signature.IsMsg a.q m) :
    Signature.sign a.q a.impl k m=PMF.pure (a.signature k m) := by
  unfold Signature.sign
  rw [Glue.out1_eq_map _ _ (by simp [Signature.sig,Signature.Alg.sign,Signature.Alg.keyGen])]
  simp only [impl,Lamport.sign_ne_keyGen,ite_false,ite_true]
  rw [signer_run _ _ _ _ _ a.P _ a.encoder a.F _ _ hm (a.bounded m hm) hk a.inputs
    (a.evaluates k hk) (a.words k hk),PMF.pure_map,PRFMAC.dec1_encodeTuple_single]
  rfl

theorem verify (a : Config) (m σ : W) (ys : List W) (hm : Signature.IsMsg a.q m)
    (hl : ys.length=a.ids.length) (hw : ∀ y∈ys,y.length=a.p.outLen) :
    Signature.verify a.q a.impl (encodeTuple ys) m σ =
      PMF.pure (Verify.verdict a.p.outLen a.f (a.targets ys m) σ) := by
  unfold Signature.verify
  rw [Glue.out1_eq_map _ _ (by simp [Signature.sig,Signature.Alg.verify,Signature.Alg.sign,Signature.Alg.keyGen])]
  simp only [impl,Lamport.verify_ne_keyGen,Lamport.verify_ne_sign,ite_false]
  rw [Verify.verifier_run _ _ _ _ _ _ _ a.P a.encoder _ _ a.computes a.images m σ ys hm
    (a.bounded m hm) a.m0_valid (a.bounded _ a.m0_valid) hl hw,PMF.pure_map,PRFMAC.dec1_encodeTuple_single]
  rfl

theorem correct (a : Config) : Signature.Correct a.q a.impl := by
  intro keys hk m hm
  rw [keyGen,PMF.mem_support_map_iff] at hk
  obtain ⟨k,hk,rfl⟩ := hk
  have hk' := BitString.length_of_mem_support_uniformList hk
  have hw : ∀ x∈a.entries k,x.length=a.p.outLen := by simpa [entries] using a.words k hk'
  have hy : ∀ y∈(a.entries k).map a.f,y.length=a.p.outLen := by
    intro y hy;obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact a.images x (hw _ hx)
  rw [Signature.verifyLaw,sign _ _ _ hk' hm,PMF.pure_bind]
  rw [publicKey,verify _ _ _ _ hm (by simp [entries]) hy]
  have ha := honest a.p.outLen a.f (a.entries k) hw (mask (a.P m))
  simp [Verify.verdict,signature,targets,ha]

theorem cost (a : Config) : Signature.cost a.impl ≤ Resources.genBound a.resources+
    signerCost a.resources.param a.v a.p a.I a.ids.length a.E.cost+Verify.factor a.resources := by
  have hg := Resources.gen_le a.resources a.ids rfl a.inputs
  have hs := signer_cost (Signature.paramsWord a.q) a.v a.p a.I a.ids a.E a.inputs
  have hv := Verify.cost a.resources a.m0 (a.f (VerifyPack.fill a.p.outLen)) (a.bounded _ a.m0_valid)
    (a.images _ (by simp [VerifyPack.fill])) a.g rfl
  apply le_trans _ (Nat.add_le_add (Nat.add_le_add hg hs) hv)
  simp only [Signature.cost,impl,resources,ite_true,Lamport.sign_ne_keyGen,Lamport.verify_ne_keyGen,
    Lamport.verify_ne_sign,ite_false,Machine.cost];omega

end Config

theorem uniform : ∃ C d : ℕ,∀ a : Config, Signature.cost a.impl≤C*(a.resources.size+1)^d := by
  obtain ⟨c,d,h⟩ := (Resources.genCost.add Resources.signCost).add Verify.poly
  exact ⟨c,d,fun a => a.cost.trans (h a.resources)⟩

end Foundations.GeneralLamport.Native
