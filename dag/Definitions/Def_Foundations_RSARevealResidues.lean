import Definitions.Def_Foundations_RSARevealRange
import Definitions.Def_Foundations_RSARevealDivisor
import Definitions.Def_Foundations_RSARevealBound
import Definitions.Def_Foundations_ThresholdRSAThreeResidues

/-! # Repeated RSA simulation over all residues

Boneh–Shoup Lemma 13.6. In a marked slot an invertible blinder can be removed
by division. A noninvertible, nonzero blinder supplies a factor that decrypts
the original challenge. The zero blinder cannot produce an accepted marked
image in the prescribed interval. Nonunit challenges are decrypted before
the adaptive strategy starts. -/
namespace Foundations.RSARevealResidues
open RevealInversion RSARevealRange ThresholdRSAThreeResidues
variable {I : Type} [DecidableEq I] {n : ℕ} [NeZero n]
abbrev Z (n : ℕ) := ZMod n

def exposed (e : ℕ) (y : Z n) (z : I → Z n) (mark : I → Bool) (j : I) :=
  if mark j then (z j)^e*y else (z j)^e

noncomputable def factorRoot (e : ℕ) (a y : Z n) :=
  let g := a.val.gcd n
  y ^ inverseExp g (n/g) e

noncomputable def remove (e : ℕ) (y a guess : Z n) :=
  if h : IsUnit a then guess * (↑h.unit⁻¹ : Z n) else factorRoot e a y

noncomputable def attack (e : ℕ) (A : Strategy I (Z n) (Z n)) (t : ℕ) (y : Z n)
    (z : I → Z n) (mark : I → Bool) : Option (Z n) := by
  classical
  exact if IsUnit y then do
    let ((j,v),_) ← run A (exposed e y z mark) (fun j => if mark j then none else some (z j)) t []
    if mark j then some (remove e y (z j) v) else none
  else some (publicRoot e y)

theorem factored (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (a : Z n) (ha : ¬IsUnit a) (hz : a≠0) (y : Z n) :
    factorRoot e a y = y ^ inverseExp p q e := by
  have hc : ¬a.val.Coprime n := by
    intro h; apply ha; rw [←ZMod.natCast_zmod_val a,ZMod.isUnit_iff_coprime]; exact h
  have hpos : 0<a.val := by
    by_contra! h; apply hz; rw [←ZMod.natCast_zmod_val a,show a.val=0 by omega]; simp
  have hlt := ZMod.val_lt a
  rcases RSAUnitRescue.divisors hp hq hne hpos (hn ▸ hlt) (hn ▸ hc) with h|h
  · rw [factorRoot,show a.val.gcd n=p from hn ▸ h,show n/p=q by rw [hn,Nat.mul_div_cancel_left _ hp.pos]]
  · have hg : a.val.gcd n=q := hn ▸ h
    rw [factorRoot,hg,show n/q=p by rw [hn,Nat.mul_div_cancel _ hq.pos]]
    exact congrArg (y^·) (congrArg (fun t : ℕ => ((e : ZMod t)⁻¹).val) (Nat.mul_comm (q-1) (p-1)))

private theorem agree (A : Strategy I (Z n) (Z n)) (ys xs : I → Z n) (o : I → Option (Z n)) :
    ∀ t l r, run A ys (fun j => some (xs j)) t l=some r →
    (∀ j ∈ r.2.map Prod.fst, o j=some (xs j)) →
    l.map Prod.fst ⊆ r.2.map Prod.fst ∧ run A ys o t l=some r
  | 0,_,_,hr,_ => by cases hr
  | t+1,l,r,hr,ho => by
    cases hs : A ys l with
    | inr v => simp [run,hs] at hr; subst r; simp [run,hs]
    | inl i =>
      obtain ⟨hh,hr'⟩ := agree A ys xs o t ((i,xs i)::l) r (by simpa [run,hs] using hr) ho
      have hok := ho i (hh (by simp))
      exact ⟨fun j hj => hh (by simp [hj]),by simpa [run,hs,hok] using hr'⟩

/-- Blinding the whole ring by the unit challenge root is a permutation. -/
def changeTable (r : (Z n)ˣ) (mark : I → Bool) : (I → Z n) ≃ (I → Z n) :=
  Equiv.piCongrRight fun i => if mark i then r.mulRight else Equiv.refl _

theorem presented (e : ℕ) (r : (Z n)ˣ) (mark : I → Bool) (z : I → Z n) :
    exposed e ((r : Z n)^e) z mark = fun j => (changeTable r mark z j)^e := by
  funext j
  cases hh : mark j <;> simp [exposed,changeTable,hh,Units.mulRight,mul_pow]

theorem success (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e)
    (A : Strategy I (Z n) (Z n)) (t : ℕ) (r : (Z n)ˣ) (mark : I → Bool) (z : I → Z n)
    (j : I) (v : Z n) (l : Transcript I (Z n))
    (hr : run A (exposed e ((r:Z n)^e) z mark) (fun i => some (changeTable r mark z i)) t [] =
      some ((j,v),l)) (hm : mark j=true) (hs : ∀ i∈l.map Prod.fst, mark i=false)
    (hv : v^e=exposed e ((r:Z n)^e) z mark j) (hY : exposed e ((r:Z n)^e) z mark j≠0) :
    ∃ o, attack e A t ((r:Z n)^e) z mark=some o ∧ o^e=(r:Z n)^e := by
  classical
  have hunit : IsUnit ((r:Z n)^e) := r.isUnit.pow _
  have hh := (agree A _ _ (fun i => if mark i then none else some (z i)) _ _ _ hr
    (fun i hi => by simp [changeTable,hs i hi])).2
  refine ⟨remove e ((r:Z n)^e) (z j) v,by simp [attack,hunit,hh,hm],?_⟩
  have hv' : v^e=(z j)^e*(r:Z n)^e := by simpa [exposed,hm] using hv
  by_cases hu : IsUnit (z j)
  · rw [remove,dif_pos hu,mul_pow,hv']
    have hh : z j*(↑hu.unit⁻¹ : Z n)=1 := by
      calc _ = (hu.unit : Z n)*(↑hu.unit⁻¹ : Z n) := congrArg (· * (↑hu.unit⁻¹ : Z n)) hu.unit_spec.symm
           _ = 1 := by simp
    calc _ = ((r:Z n)^e) * (z j*(↑hu.unit⁻¹ : Z n))^e := by rw [mul_pow]; ring
         _ = _ := by rw [hh,one_pow,mul_one]
  · have hz : z j≠0 := by intro h; apply hY; simp [exposed,hm,h,zero_pow hepos.ne']
    rw [remove,dif_neg hu,factored p q e hp hq hne hn _ hu hz]
    have hh := (key_law p q e hp hq hne he hn).2 (r:Z n)
    rw [hh]

theorem nonunit (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (A : Strategy I (Z n) (Z n)) (t : ℕ)
    (root : Z n) (h : ¬IsUnit (root^e)) (z : I → Z n) (mark : I → Bool) :
    attack e A t (root^e) z mark=some root := by
  classical
  have k := key_law p q e hp hq hne he hn
  simp [attack,h,publicRoot_correct p q e hp hq hn k.1 _ h,k.2]

end Foundations.RSARevealResidues
