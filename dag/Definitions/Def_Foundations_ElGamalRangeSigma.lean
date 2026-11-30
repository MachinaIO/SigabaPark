import Definitions.Def_Foundations_CommittedCircuit
/-! # An ElGamal range proof
Boneh–Shoup §20.4.1, pp. 839–841. The statement is an ElGamal ciphertext
and the bound is an integer bound. The shared-nonce commitments encrypt the
bits. Every exponent below 2^d has a witness; every extracted assignment
yields such an exponent. The public equations are evaluated in the group.
-/
namespace Foundations.ElGamalRangeSigma
open Cslib CommittedCircuitVector SigmaCircuit
variable {q d : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

def value (bits : Fin d → Bool) : ℕ := ∑ i, 2^i.val * (bits i).toNat

theorem value_cons (b : Bool) (bs : Fin d → Bool) :
    value (Fin.cons (α:=fun _ => Bool) b bs) = b.toNat+2*value bs := by
  simp only [value,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,
    pow_zero,one_mul,Finset.mul_sum,pow_succ']
  simp only [Nat.mul_assoc]

theorem value_lt (bits : Fin d → Bool) : value bits < 2^d := by
  induction d with
  | zero => simp [value]
  | succ n ih =>
    rw [← Fin.cons_self_tail bits,value_cons,pow_succ]
    have h := ih (Fin.tail bits)
    have hb : (bits 0).toNat ≤ 1 := by cases bits 0 <;> decide
    omega

theorem value_surj (a : ℕ) (ha : a<2^d) : ∃ bits : Fin d → Bool,value bits=a := by
  induction d generalizing a with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    simpa [value] using (show 0=a by simpa using (Nat.eq_zero_of_le_zero (by omega : a≤0)).symm)
  | succ n ih =>
    rw [pow_succ] at ha
    obtain ⟨bs,hbs⟩ := ih (a/2) (by omega)
    refine ⟨Fin.cons (α:=fun _ => Bool) (decide (a%2=1)) bs,?_⟩
    rw [value_cons,hbs]
    by_cases h : a%2=1 <;> simp [h] <;> omega

def digit (i : Fin d) : Fin (d+2) := i.succ.succ

def rangeGates (g u v e : G) : Gates q (d+2) d (G × G × ZMod q) where
  base := {
    toFun := fun x => (x 0 • g,x 0 • u+x 1 • g,x 1-∑ i : Fin d,(2:ZMod q)^i.val*x (digit i))
    map_add' := by
      intro a b
      simp [add_smul,mul_add,Finset.sum_add_distrib]; abel_nf; trivial
    map_smul' := by
      intro s a
      simp [smul_smul,smul_add,smul_sub,Finset.mul_sum,mul_sub]
      congr 2
      funext i
      ring }
  target := (v,e,0)
  left := digit
  right := digit
  output := digit

def Lang (g u v e : G) (d : ℕ) := ∃ (r : ZMod q) (a : ℕ), a<2^d ∧ v=r • g ∧ e=r • u+(a:ZMod q) • g

theorem language (g u v e : G) : (∃ x, Rel x (rangeGates (q:=q) (d:=d) g u v e)) ↔
    Lang (q:=q) g u v e d := by
  constructor
  · rintro ⟨x,he,hb⟩
    change (_,_,_) = (v,e,0) at he
    obtain ⟨hv,he,hs⟩ := (Prod.mk.inj he).imp_right Prod.mk.inj
    let bits := fun i : Fin d => decide (x (digit i)=1)
    have eq (i : Fin d) : ((bits i).toNat : ZMod q) = x (digit i) := by
      have hh := hb i
      change x (digit i) = x (digit i)*x (digit i) at hh
      have hz : x (digit i)*(x (digit i)-1)=0 := by linear_combination -hh
      rcases mul_eq_zero.mp hz with h|h
      · simp [bits,h]
      · simp [bits,sub_eq_zero.mp h]
    have hx : x 1 = (value bits : ZMod q) := by
      simpa [value,eq] using sub_eq_zero.mp hs
    exact ⟨x 0,value bits,value_lt bits,hv.symm,by rw [←hx];exact he.symm⟩
  · rintro ⟨r,a,ha,rfl,rfl⟩
    obtain ⟨bs,rfl⟩ := value_surj a ha
    let x : Assignment q (d+2) := Fin.cons r (Fin.cons (value bs : ZMod q) (fun i => ((bs i).toNat : ZMod q)))
    refine ⟨x,?_,?_⟩
    · change (_,_,_) = (_,_,_)
      simp [x,digit,value]
    · intro i
      change x (digit i) = x (digit i)*x (digit i)
      simp only [x,digit,Fin.cons_succ]
      cases bs i <;> simp
/-- On the given ciphertext the extracted exponent is its canonical plaintext
representative. The equivalence also covers the zero-bit interval. -/
theorem plaintext_iff (g u : G) (hg : Function.Injective (fun a : ZMod q => a • g))
    (r z : ZMod q) :
    (∃ x,Rel x (rangeGates (q:=q) (d:=d) g u (r • g) (r • u+z • g))) ↔ z.val<2^d := by
  rw [language]
  constructor
  · rintro ⟨s,a,ha,hrs,he⟩
    obtain rfl := hg hrs
    have hz : z=(a:ZMod q) := hg (add_left_cancel he)
    rw [hz,ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt ha
  · intro hz
    exact ⟨r,z.val,hz,rfl,by rw [ZMod.natCast_zmod_val]⟩

variable [Fintype G] [DecidableEq G] {C : Type} (ι : C ↪ ZMod q)
theorem range_spec (g u v e : G) (hg : Function.Bijective (fun a : ZMod q => a • g)) :
    let F := rangeGates (q:=q) (d:=d) g u v e
    let P := protocol (n:=d+2) (m:=d) (V:=G × G × ZMod q) ι g
    ((∃ x,P.rel x F) ↔ Lang (q:=q) g u v e d) ∧
    (∀ r z : ZMod q, v=r • g → e=r • u+z • g → ((∃ x,P.rel x F) ↔ z.val<2^d)) ∧ P.Correct ∧ P.Sound ∧
    (∀ y c, ∀ t∈(P.sim y c).support,P.accept y t.1 c t.2) ∧
    ∀ x, P.rel x F → ∀ c (D : CommittedCircuit.Transcript q (d+2) d G (G × G × ZMod q) → PMF Bool) (δ : ℝ),
      let T := fun a => SigmaAuxiliary.auxTest (inner ι g) F c D (shift (fun i => x (F.left i) • g) a)
      (∀ i<d, |(CommittedCircuit.ddh (q:=q) g false (CommittedCircuit.test (q:=q) g T i) true).toReal -
        (CommittedCircuit.ddh (q:=q) g true (CommittedCircuit.test (q:=q) g T i) true).toReal| ≤ δ) →
      |((P.view x F c).bind D true).toReal-((P.sim F c).bind D true).toReal| ≤ d*δ := by
  let F := rangeGates (q:=q) (d:=d) g u v e
  obtain ⟨hc,hs,ha,_⟩ := laws (n:=d+2) (m:=d) (V:=G × G × ZMod q) ι g hg.1
  exact ⟨language g u v e,fun r z hv he => hv ▸ he ▸ plaintext_iff g u hg.1 r z,hc,hs,ha,fun x hx c D δ => CommittedCircuit.bound g ι hg x F hx c D δ⟩
end Foundations.ElGamalRangeSigma
