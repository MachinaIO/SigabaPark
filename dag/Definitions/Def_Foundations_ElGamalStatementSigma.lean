import Definitions.Def_Foundations_SigmaCircuit

/-! # Sigma proofs about ElGamal ciphertexts
Boneh–Shoup Examples 20.1–20.3, pp. 825–827. The first protocol proves a
linear relation on two openings. The second uses only the rerandomizer.
The third applies the OR protocol to the two possible plaintexts.
-/
namespace Foundations.ElGamalStatementSigma
open Cslib SigmaCompose Crypto.Protocols.SigmaProtocol
variable {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
variable (g : G) (ι : C ↪ ZMod q)
abbrev Cipher (G : Type) := G × G × G

def opens (r : ZMod q) (a : G) (y : Cipher G) := r • g=y.2.1 ∧ r • y.1+a=y.2.2

def equalMap (y : Cipher G × Cipher G) : (ZMod q × ZMod q) →ₗ[ZMod q] G × G × G where
  toFun r := (r.1 • g,r.2 • g,r.1 • y.1.1-r.2 • y.2.1)
  map_add' _ _ := by simp [add_smul];abel
  map_smul' _ _ := by simp [smul_sub,smul_smul]

def equalTarget (y : Cipher G × Cipher G) := (y.1.2.1,y.2.2.1,y.1.2.2-y.2.2.2)

theorem equal_relation (r : ZMod q × ZMod q) (y : Cipher G × Cipher G) :
    equalMap g y r = equalTarget y ↔ ∃ a,opens g r.1 a y.1 ∧ opens g r.2 a y.2 := by
  change (_,_,_) = (_,_,_) ↔ _
  rw [Prod.mk.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨h,k,t⟩
    exact ⟨y.1.2.2-r.1 • y.1.1,⟨h,by abel⟩,k,by
      calc
        _ = y.1.2.2 - (r.1 • y.1.1-r.2 • y.2.1) := by abel
        _ = _ := by rw [t];abel⟩
  · rintro ⟨a,⟨h,t⟩,k,s⟩
    exact ⟨h,k,by rw [←t,←s];abel⟩

noncomputable def equalP := RepeatedID.liftProtocol (linear (equalMap g) equalTarget ι)
  (fun r y => ∃ a,opens g r.1 a y.1 ∧ opens g r.2 a y.2)
  (linearExtract ι) (linearSimulate (equalMap g) equalTarget ι)

theorem equal_laws : (equalP g ι).Sound ∧ (equalP g ι).HVZK := by
  refine ⟨fun y t c z d w hn ha hb => (equal_relation g _ _).mp
    (linear_specialSoundness _ _ ι y t c z d w hn ha hb),?_⟩
  exact RepeatedID.lift_zk _ _ _ _ ((linear_specialHVZK _ _ ι).mono fun r y h => (equal_relation g r y).mpr h)

noncomputable def cp := RepeatedID.liftProtocol (chaumPedersen ι g)
  (fun r y => r • g=y.2.1 ∧ r • y.1=y.2.2) (linearExtract ι)
  (linearSimulate (fun y => (LinearMap.toSpanSingleton (ZMod q) G g).prod
    (LinearMap.toSpanSingleton (ZMod q) G y.1)) Prod.snd ι)

theorem cp_laws : (cp g ι).Sound ∧ (cp g ι).HVZK :=
  ⟨chaumPedersen_specialSoundness,RepeatedID.lift_zk _ _ _ _ chaumPedersen_specialHVZK⟩

def rerand (u : G) (a b : G × G) : Cipher G := (u,a.1-b.1,a.2-b.2)
theorem rerand_relation (hg : Function.Surjective (fun a : ZMod q => a • g))
    (u : G) (a b : G × G) : (∃ r,(cp g ι).rel r (rerand u a b)) ↔
    ∃ (s t : ZMod q) (m : G),opens g s m (u,a) ∧ opens g t m (u,b) := by
  constructor
  · rintro ⟨r,h,k⟩
    change r • g=a.1-b.1 at h
    change r • u=a.2-b.2 at k
    obtain ⟨t,ht⟩ := hg b.1
    change t • g=b.1 at ht
    refine ⟨r+t,t,b.2-t • u,⟨?_,?_⟩,ht,?_⟩
    · change (r+t) • g=a.1
      rw [add_smul,h,ht];abel
    · change (r+t) • u+(b.2-t • u)=a.2
      rw [add_smul,k];abel
    · change t • u+(b.2-t • u)=b.2
      abel
  · rintro ⟨s,t,m,⟨hs,es⟩,ht,et⟩
    change s • _ + m = a.2 at es
    change t • _ + m = b.2 at et
    refine ⟨s-t,?_,?_⟩
    · change (s-t) • g=a.1-b.1
      rw [sub_smul,hs,ht]
    · change (s-t) • u=a.2-b.2
      rw [sub_smul,←es,←et];abel

variable [AddCommGroup C] [Fintype C] [DecidableEq C]
def choices (y : Cipher G) := (y,(y.1,y.2.1,y.2.2-g))

noncomputable def bitP := orP (cp g ι) (cp g ι)
theorem bit_laws : (bitP g ι).Sound ∧ (bitP g ι).HVZK :=
  ⟨or_sound _ _ (cp_laws g ι).1 (cp_laws g ι).1,or_hvzk _ _ (cp_laws g ι).2 (cp_laws g ι).2⟩

theorem bit_relation (y : Cipher G) : (∃ w,(bitP g ι).rel w (choices g y)) ↔
    ∃ (r : ZMod q) (b : Bool),opens g r (if b then g else 0) y := by
  constructor
  · rintro ⟨r|r,h,k⟩
    · exact ⟨r,false,h,by simpa [choices] using k⟩
    · exact ⟨r,true,h,by change r • y.1+g=y.2.2;exact eq_sub_iff_add_eq.mp k⟩
  · rintro ⟨r,b,h,k⟩
    cases b with
    | false => exact ⟨.inl r,h,by simpa [choices] using k⟩
    | true => exact ⟨.inr r,h,eq_sub_iff_add_eq.mpr k⟩
theorem examples (hg : Function.Surjective (fun a : ZMod q => a • g)) :
    (equalP g ι).Sound ∧ (equalP g ι).HVZK ∧
    (∀ r y,(equalP g ι).rel r y ↔ ∃ a,opens g r.1 a y.1 ∧ opens g r.2 a y.2) ∧
    (cp g ι).Sound ∧ (cp g ι).HVZK ∧ (∀ u a b,(∃ r,(cp g ι).rel r (rerand u a b)) ↔
      ∃ (s t : ZMod q) (m : G),opens g s m (u,a) ∧ opens g t m (u,b)) ∧
    (bitP g ι).Sound ∧ (bitP g ι).HVZK ∧ (∀ y,(∃ w,(bitP g ι).rel w (choices g y)) ↔
      ∃ (r : ZMod q) (b : Bool),opens g r (if b then g else 0) y) :=
  ⟨(equal_laws g ι).1,(equal_laws g ι).2,fun _ _ => Iff.rfl,(cp_laws g ι).1,(cp_laws g ι).2,
    rerand_relation g ι hg,(bit_laws g ι).1,(bit_laws g ι).2,bit_relation g ι⟩
end Foundations.ElGamalStatementSigma
