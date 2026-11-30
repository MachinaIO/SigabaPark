import Definitions.Def_Foundations_GeneralLamportRedEnd
import Definitions.Def_Foundations_HORSInversion

/-! # Clocked HORS signatures and one-way reduction
Boneh–Shoup §14.4. The encoder computes the membership bitmap of the chosen
fixed-weight subset. A single PRF seed supplies the preimage words. Each
signature carries exactly the selected words in increasing index order. -/
namespace Foundations.HORSNative
open SigabaNeo Cslib GeneralLamport.Native
structure Params where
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
  ell : ℕ
  positive : 0<ell
  weight : ∀ m,Signature.IsMsg q m → (P m).card=ell
  injective : ∀ m m',Signature.IsMsg q m → Signature.IsMsg q m' → P m=P m' → m=m'
  deterministic : E.Deterministic
  encode : ∀ m,Signature.IsMsg q m → E.run m=PMF.pure (mask (P m))
  level : ℕ
  g : Impl IterOneWay.sig
  f : W → W
  computes : Lamport.Computes (Lamport.owParams level p.outLen) g f
  images : ∀ x : W,x.length=p.outLen → (f x).length=p.outLen
  F : W → W → W
  evaluates : ∀ k : W,k.length=p.keyLen → ∀ x∈ids,PRF.eval p I k x=PMF.pure (F k x)
  words : ∀ k : W,k.length=p.keyLen → ∀ x∈ids,(F k x).length=p.outLen


def config (p : Params) : Config where
  q := p.q
  v := p.v
  m0 := p.m0
  m0_valid := p.m0_valid
  bounded := p.bounded
  p := p.p
  I := p.I
  ids := p.ids
  distinct := p.distinct
  inputs := p.inputs
  P := p.P
  E := p.E
  encoder := ⟨p.deterministic,p.encode,fun m hm => Finset.card_pos.mp ((p.weight m hm).symm ▸ p.positive),
    fun m m' hm hm' ne sub => ne (p.injective m m' hm hm' (Finset.eq_of_subset_of_card_le sub (by rw [p.weight m hm,p.weight m' hm'])))⟩
  level := p.level
  g := p.g
  f := p.f
  computes := p.computes
  images := p.images
  F := p.F
  evaluates := p.evaluates
  words := p.words

def entry (p : Params) (key : W) (i : Fin p.ids.length) := p.F key p.ids[i]
theorem openings (p : Params) (k m : W) :
    (config p).signature k m=encodeTuple ((ordered (p.P m)).map (entry p k)) := by
  unfold Config.signature Config.entries
  change encodeTuple (select (mask (p.P m)) (p.ids.map (p.F k)))=_
  have e : List.ofFn (entry p k)=p.ids.map (p.F k) := by
    apply List.ext_getElem (by simp);intro i hi hj;simp [entry]
  rw [←e,select_ordered]

theorem length_ordered {n : ℕ} (S : Finset (Fin n)) : (ordered S).length=S.card := by
  have h : (ordered S).toFinset=S := by ext; simp [ordered]
  have nd : (ordered S).Nodup := (List.nodup_finRange _).filter _
  exact (List.toFinset_card_of_nodup nd).symm.trans (congrArg Finset.card h)

theorem signing (p : Params) (k m : W) (hk : k.length=p.p.keyLen) (hm : Signature.IsMsg p.q m) :
    Signature.sign p.q (config p).impl k m=PMF.pure (encodeTuple ((ordered (p.P m)).map (entry p k))) ∧
    ((config p).signature k m).length=p.ell*(2*p.p.outLen+1) := by
  constructor
  · exact ((config p).sign k m hk hm).trans (congrArg PMF.pure (openings p k m))
  · rw [openings,Glue.length_encodeTuple_eq _ p.p.outLen,List.length_map,length_ordered,p.weight m hm]
    intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact p.words _ hk _ (List.getElem_mem ..)

theorem security : ∃ C d : ℕ, ∀ (p : Params) (A : Machine 1), ∃ j : Fin p.ids.length,
    let a := config p
    let D := Clocked.distinguisher a A
    let B := Clocked.inverter a A j
    D.cost≤C*(a.resources.size+1)^d*A.cost ∧ B.cost≤C*(a.resources.size+1)^d*A.cost ∧
    prob (Signature.forgeExp p.q a.impl (some 1) A) (Signature.Wins p.q) ≤
      p.ids.length*((IterOneWay.iowExp (Lamport.owParams p.level p.p.outLen) p.g B) true).toReal+
      |outputsOne (PRF.prfExp p.p (PRF.realFun p.p p.I) D)-outputsOne (PRF.prfExp p.p (PRF.idealFun p.p) D)| := by
  classical
  obtain ⟨C,d,cost⟩ := Clocked.uniform
  refine ⟨C,d,?_⟩;intro p A
  let a := config p
  let rate := fun j : Fin p.ids.length => ((Clocked.game a A j) true).toReal
  obtain ⟨i,hi⟩ := a.encoder.nonempty a.m0 a.m0_valid
  obtain ⟨j,_,best⟩ := Finset.exists_max_image Finset.univ rate ⟨i,Finset.mem_univ i⟩
  refine ⟨j,(cost a A).1,(cost a A).2 j,?_⟩
  have total : (∑ i : Fin p.ids.length, rate i) ≤ (p.ids.length : ℝ) * rate j := calc
    _ ≤ ∑ _i : Fin p.ids.length, rate j := Finset.sum_le_sum (fun i hi => best i hi)
    _ = _ := by simp
  have h := Clocked.concrete a A
  rw [Ports.prf_gap a A _ (RedDistinguish.table_law a A)] at h
  exact h.trans (add_le_add_left total _)
end Foundations.HORSNative
