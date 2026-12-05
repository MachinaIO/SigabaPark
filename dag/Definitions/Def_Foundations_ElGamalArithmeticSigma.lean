import Definitions.Def_Foundations_SigmaCircuit
/-! # Encrypted products, bits and polynomial evaluations
Boneh–Shoup Examples 20.4–20.6. The public data are actual group elements.
A ciphertext opening supplies the auxiliary equations for each multiplication.
The polynomial construction supports all degrees, including zero.
-/
namespace Foundations.ElGamalArithmeticSigma
open Cslib SigmaCircuit
variable {q d : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

def enc (g u : G) (r x : ZMod q) := (r • g,r • u+x • g)

def groupRows {n k : ℕ} (g u : G) (nonce msg : Fin k → Fin n) :
    Assignment q n →ₗ[ZMod q] (Fin k → G × G) where
  toFun x i := enc g u (x (nonce i)) (x (msg i))
  map_add' a b := by funext i;simp [enc,add_smul]; abel
  map_smul' s a := by funext i;simp [enc,smul_add,smul_smul]

def productFormula (g u : G) (cs : Fin 3 → G × G) : Formula q 6 1 G (Fin 3 → G × G) where
  base := groupRows g u (Fin.castAdd 3) (Fin.natAdd 3)
  target := cs
  nonce _ := 0
  left _ := 3
  right _ := 4
  output _ := 5
  u _ := u
  v _ := (cs 0).1
  e _ := (cs 0).2

theorem product_iff (g u : G) (cs : Fin 3 → G × G) :
    (∃ x,relation g (productFormula (q:=q) g u cs) x) ↔
    ∃ (r a : Fin 3 → ZMod q), (∀ i,enc g u (r i) (a i)=cs i) ∧ a 2=a 1*a 0 := by
  constructor
  · rintro ⟨x,h,k⟩
    exact ⟨fun i => x (Fin.castAdd 3 i),fun i => x (Fin.natAdd 3 i),congrFun h,(k 0).2.2⟩
  · rintro ⟨r,a,h,k⟩
    refine ⟨Fin.append r a,?_,?_⟩
    · funext i
      change enc g u (Fin.append r a (Fin.castAdd 3 i)) (Fin.append r a (Fin.natAdd 3 i)) = cs i
      rw [Fin.append_left,Fin.append_right];exact h i
    · intro i
      have e := h 0
      have hr := congrArg Prod.fst e
      have he := congrArg Prod.snd e
      change (_ ∧ _ ∧ _)
      have base (j : Fin 3) := Fin.append_left r a j
      have msg (j : Fin 3) := Fin.append_right r a j
      change Fin.append r a (Fin.castAdd 3 0) • g = _ ∧
        Fin.append r a (Fin.castAdd 3 0) • u + Fin.append r a (Fin.natAdd 3 0) • g = _ ∧
        Fin.append r a (Fin.natAdd 3 2)= Fin.append r a (Fin.natAdd 3 1)*Fin.append r a (Fin.natAdd 3 0)
      simpa only [base,msg,productFormula,enc] using And.intro hr (And.intro he k)

def bitFormula (g u : G) (c : G × G) : Formula q 2 1 G (ZMod q) where
  base := 0
  target := 0
  nonce _ := 0
  left _ := 1
  right _ := 1
  output _ := 1
  u _ := u
  v _ := c.1
  e _ := c.2

theorem bit_iff (g u : G) (c : G × G) :
    (∃ x,relation g (bitFormula (q:=q) g u c) x) ↔
    ∃ (r : ZMod q) (b : Bool),enc g u r (b.toNat : ZMod q)=c := by
  constructor
  · rintro ⟨x,_,h⟩
    obtain ⟨hv,he,hb⟩ := h 0
    change x 1=x 1*x 1 at hb
    have hz : x 1*(x 1-1)=0 := by linear_combination -hb
    rcases mul_eq_zero.mp hz with b|b
    · exact ⟨x 0,false,by simpa [enc,bitFormula,b,Prod.ext_iff] using And.intro hv he⟩
    · exact ⟨x 0,true,by simpa [enc,bitFormula,sub_eq_zero.mp b,Prod.ext_iff] using And.intro hv he⟩
  · rintro ⟨r,b,h⟩
    refine ⟨![r,(b.toNat : ZMod q)],rfl,fun _ => ?_⟩
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h,by cases b <;> simp [bitFormula]⟩

def fixed (i : Fin 4) : Fin (4+(d+1)) := Fin.castAdd _ i
def powerIdx (i : Fin (d+1)) : Fin (4+(d+1)) := Fin.natAdd 4 i

def polynomialFormula (g u : G) (c c' : G × G) (a : Fin (d+1) → ZMod q) :
    Formula q (4+(d+1)) d G ((G × G) × (G × G) × ZMod q × ZMod q) where
  base := {
    toFun := fun x => (enc g u (x (fixed 0)) (x (fixed 1)),enc g u (x (fixed 2)) (x (fixed 3)),
      x (powerIdx 0),x (fixed 3)-∑ i,a i*x (powerIdx i))
    map_add' := by
      intro x y
      simp [enc,add_smul,mul_add,Finset.sum_add_distrib];abel_nf;trivial
    map_smul' := by
      intro s x
      simp [enc,smul_add,smul_smul,mul_sub,Finset.mul_sum,mul_left_comm] }
  target := (c,c',1,0)
  nonce _ := fixed 0
  left _ := fixed 1
  right i := powerIdx i.castSucc
  output i := powerIdx i.succ
  u _ := u
  v _ := c.1
  e _ := c.2

theorem polynomial_iff (g u : G) (c c' : G × G) (a : Fin (d+1) → ZMod q) :
    (∃ x,relation g (polynomialFormula g u c c' a) x) ↔
      ∃ r v s w : ZMod q, enc g u r v=c ∧ enc g u s w=c' ∧ w=∑ i,a i*v^i.val := by
  constructor
  · rintro ⟨x,h,k⟩
    change (_,_,_,_) = (c,c',1,0) at h
    obtain ⟨hin,hout,hz,hw⟩ := (Prod.mk.inj h).imp_right (fun h => (Prod.mk.inj h).imp_right Prod.mk.inj)
    refine ⟨_,_,_,_,hin,hout,?_⟩
    have pw (i : Fin (d+1)) : x (powerIdx i)=x (fixed 1)^i.val := by
      induction i using Fin.induction with
      | zero => simpa using hz
      | succ j ih =>
        change x (powerIdx j.succ)=x (fixed 1)^(j.val+1)
        rw [show x (powerIdx j.succ)=x (powerIdx j.castSucc)*x (fixed 1) from (k j).2.2,ih,pow_succ]
        rfl
    simpa only [pw] using sub_eq_zero.mp hw
  · rintro ⟨r,v,s,w,hi,ho,hw⟩
    let x := Fin.append ![r,v,s,w] (fun i : Fin (d+1) => v^i.val)
    have cf (i : Fin 4) : x (fixed i) = ![r,v,s,w] i := Fin.append_left .. 
    have cp (i : Fin (d+1)) : x (powerIdx i)=v^i.val := Fin.append_right .. 
    refine ⟨x,?_,fun i => ?_⟩
    · change (_,_,_,_) = (c,c',1,0)
      simp [cf,cp,hi,hw]
      rwa [←hw]
    · change x (fixed 0) • g=c.1 ∧ x (fixed 0) • u+x (fixed 1) • g=c.2 ∧
        x (powerIdx i.succ)=x (powerIdx i.castSucc)*x (fixed 1)
      simpa [cf,cp,pow_succ,enc] using And.intro (congrArg Prod.fst hi) (congrArg Prod.snd hi)
variable {C : Type} [DecidableEq G] (ι : C ↪ ZMod q)
def ProtocolFor {n m : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod q) V] [DecidableEq V]
    (g : G) (F : Formula q n m G V) (L : Prop) :=
  let P := protocol (n:=n) (m:=m) (V:=V) g ι
  let R := fun x f => relation g f x
  let ex := fun y t c z d w => (Crypto.Protocols.SigmaProtocol.linearExtract ι y t c z d w : Extended q n m).1
  let sim := Crypto.Protocols.SigmaProtocol.linearSimulate (equations g) target ι
  ((∃ x,R x F) ↔ L) ∧ P.Complete R ∧ P.SpecialSoundness R ex ∧ P.SpecialHVZK R sim

theorem examples (g u : G) (hg : Function.Injective (fun a : ZMod q => a • g))
    (cs : Fin 3 → G × G) (c c' : G × G) (a : Fin (d+1) → ZMod q) :
    ProtocolFor ι g (productFormula g u cs) (∃ (r z : Fin 3 → ZMod q),
      (∀ i,enc g u (r i) (z i)=cs i) ∧ z 2=z 1*z 0) ∧
    ProtocolFor ι g (bitFormula g u c) (∃ (r : ZMod q) (b : Bool), enc g u r (b.toNat : ZMod q)=c) ∧
    ProtocolFor ι g (polynomialFormula g u c c' a) (∃ r v s w : ZMod q,
      enc g u r v=c ∧ enc g u s w=c' ∧ w=∑ i,a i*v^i.val) :=
  ⟨⟨product_iff g u cs,laws g ι hg⟩,⟨bit_iff g u c,laws g ι hg⟩,⟨polynomial_iff g u c c' a,laws g ι hg⟩⟩
end Foundations.ElGamalArithmeticSigma
