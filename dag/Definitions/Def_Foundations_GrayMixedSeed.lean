import Definitions.Def_Foundations_GrayMixedMonitor

/-! In the actual single-key game, the seed is the primitive's value at zero.
The monitor stops on its first attempted padded-final call at that address. -/
namespace Foundations.GrayMixedSeed
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion HashComposeTrace GrayMixedMonitor GrayPaddedRisk
open GrayChecksumGame (Idx digest)
open scoped Classical
def erase {M Y : Type} : Tree M Y → Tree M Y
  | .pure _ => .pure false
  | .liftBind x k => .liftBind x (fun y => erase (k y))
theorem path {M Y : Type} (f : M → Y) (a : Tree M Y) : record f (erase a)=(false,(record f a).2) := by
  induction a with
  | pure => rfl
  | liftBind x k ih =>
    change ((record f (erase (k (f x)))).1,(x,f x)::(record f (erase (k (f x)))).2)=_
    rw [ih]; rfl
noncomputable def finish {n L : ℕ} (h : Safe n L → Block n) (z : Bool × Block n) :=
  if p : z=(false,0) then 0 else h (.inr ⟨z,p⟩)

theorem monitor {n L : ℕ} (a : Tree (Mixed n L) (Block n))
    (f : Idx n L → Block n) (g : Bool × Block n → Block n) (h : Safe n L → Block n)
    (hi : ∀ z,h (.inl z)=f z) (he : ∀ z : Ends n,h (.inr z)=g z.val) :
    (transcript h (stop true (erase a))).1=true ↔ marked f (record (g ∘ key f) a) := by
  have eq := (GrayMixedMonitor.trace f g h hi he true (erase a)).1
  rw [path] at eq
  rw [eq]
  simp [marked]
theorem cap {n L : ℕ} (a : Tree (Mixed n L) (Block n)) (Q : ℕ)
    (bound : ∀ g,(record g a).2.length ≤ Q) (h : Safe n L → Block n) :
    (transcript h (stop true (erase a))).2.length ≤ (L+1)*Q := by
  have v := (GrayMixedMonitor.trace (h ∘ Sum.inl) (finish h) h (fun _ => rfl)
    (fun z => by simp [finish,z.property]) true (erase a)).2
  rw [path] at v
  exact v.trans (Nat.mul_le_mul_left _ (bound _))
def tables {n L : ℕ} : ((Idx n L → Block n) × ((Bool × Block n) → Block n)) ≃ (All n L → Block n) where
  toFun x := Sum.elim x.1 x.2
  invFun f := (f ∘ Sum.inl,f ∘ Sum.inr)
  left_inv _ := rfl
  right_inv f := by funext z;cases z <;> rfl

theorem ideal {n L : ℕ} (a : Tree (Mixed n L) (Block n)) (Q : ℕ)
    (bound : ∀ g,(record g a).2.length ≤ Q) :
    prob (Probability.PMF.uniformOfFintype (Safe n L → Block n))
      (fun h => (transcript h (stop true (erase a))).1=true) ≤ ((Q+1).choose 2:ℝ)/2^n := by
  let H := Probability.PMF.uniformOfFintype (Idx n L → Block n)
  let U := Probability.PMF.uniformOfFintype ((Bool × Block n) → Block n)
  let V := Probability.PMF.uniformOfFintype (All n L → Block n)
  have score {α β : Type} (D : PMF α) (F : α → β) (P : β → Prop) :
      prob (D.map F) P=prob D (fun z => P (F z)) := by unfold prob;rw [PMF.toOuterMeasure_map_apply];rfl
  have project := Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α:=Block n) (incl (n:=n) (L:=L))
  rw [← project,score,←Probability.PMF.uniformOfFintype_map_equiv tables,score,←Probability.PMF.uniformOfFintype_prod]
  have event (f : Idx n L → Block n) (g : Bool × Block n → Block n) :=
    monitor a f g ((tables (f,g)) ∘ incl) (fun _ => rfl) (fun _ => rfl)
  have law : (H.bind fun f => U.map fun g => (f,record (g ∘ key f) a))=
      (H.bind fun f => U.map fun g => (f,g)).map (fun z => (z.1,record (z.2 ∘ key z.1) a)) := by
    simp [PMF.map_bind,PMF.map_comp,Function.comp_def]
  have hr := GrayPaddedRisk.adaptive a Q bound
  change prob (H.bind fun f => U.map fun g => (f,record (g ∘ key f) a)) _≤_ at hr
  rw [law,score] at hr
  convert hr using 2
  funext z
  exact propext (event z.1 z.2)

def inner {n L : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (g : Block n → Block n) (z : Idx n L) :=
  g (z.2 + GrayParallelMAC.scale e (e (GrayParallelMAC.gray n (z.1.val+1))) (g 0))
def outer {n : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K) (g : Block n → Block n)
    (z : Bool × Block n) := g (if z.1 then z.2 + GrayParallelMAC.scale e X⁻¹ (g 0) else z.2)

theorem actual {n L : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K)
    (last : Fin (2^n)) (hl : L<last.val) (mask : e (GrayParallelMAC.gray n last.val)=X⁻¹)
    (a : Tree (Mixed n L) (Block n)) (Q : ℕ) (bound : ∀ g,(record g a).2.length ≤ Q) :
    prob (Probability.PMF.uniformOfFintype (Block n → Block n))
      (fun g => marked (inner e g) (record (outer e X g ∘ key (inner e g)) a)) ≤
      ((((L+1)*Q+1).choose 2 : ℝ)+((Q+1).choose 2 : ℝ))/2^n := by
  let c := code last hl
  let addr := fun s z => GrayAddressCollision.address e s (c (some z))
  have g0 : GrayParallelMAC.gray n 0=0 := by funext b;simp [GrayParallelMAC.gray];rfl
  have un (z : Option (Safe n L)) : c z=place last hl z := rfl
  have seed (s : Block n) : GrayAddressCollision.address e s (c none)=0 := by
    simp [GrayAddressCollision.address,un,place,g0,GrayParallelMAC.scale]
  have ev (g : Block n → Block n) :=
    monitor a (inner e g) (outer e X g) (g ∘ addr (g 0)) (fun _ => rfl) (by
      rintro ⟨⟨b,z⟩,hz⟩;cases b <;>
        simp [addr,outer,GrayAddressCollision.address,un,place,g0,GrayParallelMAC.scale,mask])
  have sw := GraySeedSwitch.switching e c seed (stop true (erase a)) ((L+1)*Q) (cap a Q bound)
  dsimp only at sw
  change |prob _ (fun g => (transcript (g ∘ addr (g 0)) _).1=true)-_|≤_ at sw
  simp_rw [ev] at sw
  have hi := ideal a Q bound
  rw [add_div]
  linarith [(abs_sub_le_iff.mp sw).1]
end Foundations.GrayMixedSeed
