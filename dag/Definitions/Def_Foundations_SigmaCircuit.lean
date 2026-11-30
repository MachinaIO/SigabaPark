import Definitions.Def_Foundations_RepeatedID

/-! # A Sigma protocol for circuits with encrypted multiplication inputs

Boneh–Shoup v0.6, §20.2.1, pp. 829–831. Public coefficients, commitments and
ciphertexts are genuine group elements. The prover extends its assignment by one
product per nonlinear gate. The extractor discards the temporary coordinates.
-/
namespace Foundations.SigmaCircuit
open Cslib Crypto.Protocols.SigmaProtocol
variable {q n m : ℕ} [Fact q.Prime] {G V : Type}
  [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V]
abbrev Assignment (q n : ℕ) := Fin n → ZMod q
abbrev Extended (q n m : ℕ) := Assignment q n × Assignment q m
abbrev Image (G V : Type) (m : ℕ) := V × (Fin m → G × G × G × G)

structure Formula (q n m : ℕ) (G V : Type) [AddCommGroup V] [Module (ZMod q) V] where
  base : Assignment q n →ₗ[ZMod q] V
  target : V
  nonce : Fin m → Fin n
  left : Fin m → Fin n
  right : Fin m → Fin n
  output : Fin m → Fin n
  u : Fin m → G
  v : Fin m → G
  e : Fin m → G

variable (g : G) (F : Formula q n m G V)
def relation (x : Assignment q n) := F.base x=F.target ∧ ∀ i,
  x (F.nonce i) • g=F.v i ∧ x (F.nonce i) • F.u i + x (F.left i) • g=F.e i ∧
    x (F.output i)=x (F.right i)*x (F.left i)

def extend (x : Assignment q n) : Extended q n m :=
  (x,fun i => x (F.right i)*x (F.nonce i))

def equations : Extended q n m →ₗ[ZMod q] Image G V m where
  toFun w := (F.base w.1,fun i =>
    (w.1 (F.nonce i) • g,w.1 (F.nonce i) • F.u i + w.1 (F.left i) • g,
     w.1 (F.right i) • F.v i - w.2 i • g,
     w.1 (F.right i) • F.e i - (w.2 i • F.u i+w.1 (F.output i) • g)))
  map_add' a b := by
    apply Prod.ext (map_add ..)
    funext i
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Prod.mk_add_mk,add_smul,Prod.mk.injEq]
    all_goals try constructor
    all_goals try constructor
    all_goals try abel
  map_smul' s a := by
    apply Prod.ext (map_smul ..)
    funext i
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Prod.smul_mk,smul_sub,smul_add,smul_smul,RingHom.id_apply,smul_eq_mul]

def target : Image G V m := (F.target,fun i => (F.v i,F.e i,0,0))

theorem extension (x : Assignment q n) (hx : relation g F x) : equations g F (extend F x)=target F := by
  apply Prod.ext hx.1
  funext i
  obtain ⟨hn,he,ho⟩ := hx.2 i
  simp only [equations,LinearMap.coe_mk,AddHom.coe_mk,extend,target,← hn,← he,ho,smul_add,smul_smul,sub_self]

theorem projection (hg : Function.Injective (fun a : ZMod q => a • g)) (w : Extended q n m)
    (hw : equations g F w = target F) : relation g F w.1 := by
  refine ⟨congrArg Prod.fst hw,fun i => ?_⟩
  have h := congrArg (fun a : Image G V m => a.2 i) hw
  change (_,_,_,_) = (_,_,_,_) at h
  obtain ⟨hn,he,hm,hz⟩ := Prod.mk.injEq .. |>.mp h |>.imp_right (fun e => Prod.mk.inj e |>.imp_right Prod.mk.inj)
  refine ⟨hn,he,?_⟩
  have tm : w.1 (F.right i) * w.1 (F.nonce i) = w.2 i := by
    apply hg
    dsimp only
    rw [← smul_smul,hn]
    exact sub_eq_zero.mp hm
  apply hg
  have hh := sub_eq_zero.mp hz
  rw [← he,smul_add,smul_smul,smul_smul,tm] at hh
  exact (add_left_cancel hh).symm

variable {C : Type} [DecidableEq V] [DecidableEq G] (ι : C ↪ ZMod q)

noncomputable def protocol : Crypto.Protocols.SigmaProtocol (Assignment q n) (Formula q n m G V)
    (Image G V m) C (Extended q n m) where
  State := Extended q n m
  commit x F := (linear (equations g) target ι).commit (extend F x) F
  respond x F s c := (linear (equations g) target ι).respond (extend F x) F s c
  verify := (linear (equations g) target ι).verify

theorem laws (hg : Function.Injective (fun a : ZMod q => a • g)) :
    let P := protocol (n:=n) (m:=m) (V:=V) g ι
    let R := fun x F => relation g F x
    let ex := fun y t c z d w => (linearExtract ι y t c z d w : Extended q n m).1
    let sim := linearSimulate (equations g) target ι
    P.Complete R ∧ P.SpecialSoundness R ex ∧ P.SpecialHVZK R sim := by
  dsimp only
  have hc := linear_complete (equations (q:=q) (n:=n) (m:=m) (V:=V) g) target ι
  have hs := linear_specialSoundness (equations (q:=q) (n:=n) (m:=m) (V:=V) g) target ι
  have hz := linear_specialHVZK (equations (q:=q) (n:=n) (m:=m) (V:=V) g) target ι
  exact ⟨fun x F h => hc (extend F x) F (extension g F x h),
    fun F t c z d w hn ha hb => projection g F hg _ (hs F t c z d w hn ha hb),
    ⟨hz.accepts,fun x F h => hz.transcript_eq (extend F x) F (extension g F x h)⟩⟩
end Foundations.SigmaCircuit
