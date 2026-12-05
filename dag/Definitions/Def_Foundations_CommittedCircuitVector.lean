import Definitions.Def_Foundations_SigmaAuxiliary

/-! # Nonlinear Sigma proofs with freshly committed multiplicands

Boneh–Shoup v0.6, §20.4.3, eq. (20.12), p. 841. One nonce is shared by
all gates. Each gate gets its own random public base and ciphertext. The
simulator sends independent dummy ciphertexts, then simulates the linear
proof. All transmitted auxiliary values are group elements.
-/
namespace Foundations.CommittedCircuitVector
open Cslib SigmaCompose SigmaCircuit SigmaAuxiliary RepeatedID
variable {q n m : ℕ} [Fact q.Prime] {G V : Type}
  [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V]
structure Gates (q n m : ℕ) (V : Type) [AddCommGroup V] [Module (ZMod q) V] where
  base : Assignment q n →ₗ[ZMod q] V
  target : V
  left : Fin m → Fin n
  right : Fin m → Fin n
  output : Fin m → Fin n

abbrev Aux (G : Type) (m : ℕ) := G × (Fin m → G) × (Fin m → G)

def tailLinear : Assignment q (n+1) →ₗ[ZMod q] Assignment q n where
  toFun x i := x i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def formula (F : Gates q n m V) (a : Aux G m) : Formula q (n+1) m G V where
  base := F.base.comp tailLinear
  target := F.target
  nonce _ := 0
  left i := (F.left i).succ
  right i := (F.right i).succ
  output i := (F.output i).succ
  u := a.2.1
  v _ := a.1
  e := a.2.2

def Rel (x : Assignment q n) (F : Gates q n m V) := F.base x=F.target ∧
  ∀ i, x (F.output i)=x (F.right i)*x (F.left i)

def aux (g : G) (F : Gates q n m V) (x : Assignment q n) (r : ZMod q) (u : Fin m → G) : Aux G m :=
  (r • g,u,fun i => r • u i + x (F.left i) • g)

theorem extended (g : G) (F : Gates q n m V) {x : Assignment q n} (hx : Rel x F) (r : ZMod q) (u : Fin m → G) :
    relation g (formula F (aux g F x r u)) (Fin.cons r x) := by
  constructor
  · simpa [formula,tailLinear] using hx.1
  · intro i
    simp [formula,aux,hx.2]

theorem projected (g : G) (F : Gates q n m V) (a : Aux G m) (w : Assignment q (n+1))
    (hw : relation g (formula F a) w) : Rel (tailLinear w) F :=
  ⟨hw.1,fun i => (hw.2 i).2.2⟩

variable [Fintype G] [DecidableEq G] [DecidableEq V] {C : Type} (ι : C ↪ ZMod q)
variable (g : G)
noncomputable def prepare (x : Assignment q n) (F : Gates q n m V) : PMF (Aux G m × Assignment q (n+1)) :=
  (Probability.PMF.uniformOfFintype (ZMod q)).bind fun r =>
    (Probability.PMF.uniformOfFintype (Fin m → G)).map fun u => (aux g F x r u,Fin.cons r x)

noncomputable def dummyAux (_ : Gates q n m V) : PMF (Aux G m) :=
  (Probability.PMF.uniformOfFintype (ZMod q)).bind fun r =>
    (Probability.PMF.uniformOfFintype ((Fin m → G) × (Fin m → G))).map fun h => (r • g,h)

noncomputable def inner : Protocol C (Assignment q (n+1)) (Gates q n m V × Aux G m)
    (Image G V m) (Extended q (n+1) m) :=
  let f := fun a : Gates q n m V × Aux G m => formula a.1 a.2
  let J := SigmaCircuit.protocol (n:=n+1) (m:=m) (V:=V) g ι
  { rel := fun x a => relation g (f a) x
    prover := fun x a => (J.commit x (f a)).map fun ts => (ts.1,J.respond x (f a) ts.2)
    accept := fun a => J.Accepts (f a)
    extract := fun a t c z d w => (Crypto.Protocols.SigmaProtocol.linearExtract ι (f a) t c z d w).1
    sim := fun a => Crypto.Protocols.SigmaProtocol.linearSimulate (equations g) target ι (f a) }

theorem inner_laws (hg : Function.Injective (fun a : ZMod q => a • g)) :
    (inner (n:=n) (m:=m) (V:=V) ι g).Sound ∧ (inner (n:=n) (m:=m) (V:=V) ι g).HVZK := by
  obtain ⟨_,hs,hz⟩ := SigmaCircuit.laws (n:=n+1) (m:=m) (V:=V) g ι hg
  refine ⟨fun a => hs (formula a.1 a.2),fun a => hz.accepts (formula a.1 a.2),?_⟩
  intro x a hx c
  simpa only [inner,Protocol.view,PMF.map_comp,Function.comp_def,Crypto.Protocols.SigmaProtocol.transcript]
    using hz.transcript_eq x (formula a.1 a.2) hx c

noncomputable def protocol := outer (inner (n:=n) (m:=m) (V:=V) ι g) Rel (prepare g) (dummyAux g) tailLinear

theorem valid (x : Assignment q n) (F : Gates q n m V) (h : Rel x F) :
    ∀ a∈(prepare g x F).support, (inner ι g).rel a.2 (F,a.1) := by
  intro a ha
  rw [prepare,PMF.mem_support_bind_iff] at ha
  obtain ⟨r,_,hr⟩ := ha
  obtain ⟨u,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  exact extended g F h r u

theorem laws (hg : Function.Injective (fun a : ZMod q => a • g)) :
    let P := protocol (n:=n) (m:=m) (V:=V) ι g
    P.Correct ∧ P.Sound ∧
    (∀ F c, ∀ v∈(P.sim F c).support, P.accept F v.1 c v.2) ∧
    ∀ x F, Rel x F → ∀ c (D : ((Aux G m × Image G V m) × Extended q (n+1) m) → PMF Bool),
      let test := auxTest (inner ι g) F c D
      (P.view x F c).bind D = ((prepare g x F).map Prod.fst).bind test ∧
      (P.sim F c).bind D = (dummyAux g F).bind test := by
  obtain ⟨hs,hz⟩ := inner_laws (n:=n) (m:=m) (V:=V) ι g hg
  exact ⟨correct _ _ _ _ _ hz (valid ι g),sound _ _ _ _ _ hs (projected g),accepts _ _ _ _ _ hz,
    distinguishing_law _ _ _ _ _ hz (valid ι g)⟩

noncomputable def dhPads : PMF (Aux G m) :=
  (Probability.PMF.uniformOfFintype (ZMod q)).bind fun r =>
    (Probability.PMF.uniformOfFintype (Fin m → G)).map fun u => (r • g,u,fun i => r • u i)

def shift (mask : Fin m → G) (a : Aux G m) : Aux G m := (a.1,a.2.1,a.2.2+mask)

theorem prepared_pads (x : Assignment q n) (F : Gates q n m V) :
    (prepare g x F).map Prod.fst = (dhPads (q:=q) g).map (shift (fun i => x (F.left i) • g)) := by
  simp only [prepare,dhPads,PMF.map_bind,PMF.map_comp]
  rfl

theorem uniform_pads (F : Gates q n m V) (mask : Fin m → G) :
    (dummyAux g F).map (shift mask) = dummyAux g F := by
  simp only [dummyAux,PMF.map_bind,PMF.map_comp]
  congr 1
  funext r
  have h := Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight ((0,mask) : (Fin m → G) × (Fin m → G)))
  have he := congrArg (PMF.map (fun u : (Fin m → G) × (Fin m → G) => (r • g,u))) h
  rw [PMF.map_comp] at he
  refine Eq.trans ?_ he
  congr 1
  funext v
  rcases v with ⟨u,e⟩
  simp [Function.comp_def,shift,Equiv.coe_addRight]

theorem ddh_reduction (hg : Function.Injective (fun a : ZMod q => a • g)) (x : Assignment q n)
    (F : Gates q n m V) (hx : Rel x F) (c : C) (D : ((Aux G m × Image G V m) × Extended q (n+1) m) → PMF Bool) :
    let P := protocol (V:=V) ι g
    let test := fun a => auxTest (inner ι g) F c D (shift (fun i => x (F.left i) • g) a)
    (P.view x F c).bind D = (dhPads (q:=q) g).bind test ∧
      (P.sim F c).bind D = (dummyAux g F).bind test := by
  obtain ⟨h₀,h₁⟩ := (laws (n:=n) (m:=m) (V:=V) ι g hg).2.2.2 x F hx c D
  constructor
  · rw [h₀,prepared_pads,PMF.bind_map]
    rfl
  · rw [h₁]
    exact (congrArg (fun μ : PMF (Aux G m) => μ.bind (auxTest (inner ι g) F c D))
      (uniform_pads g F (fun i => x (F.left i) • g))).symm.trans (by rw [PMF.bind_map];rfl)
end Foundations.CommittedCircuitVector
