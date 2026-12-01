import Definitions.Def_Foundations_ThresholdVESSLinearTape

/-! The common-challenge ElGamal proof's normalized coordinates are linear
in the public generator, keys, ciphertexts and coefficient commitments.
Evaluating the same expressions on coordinate vectors produces the matrix
for the raw board preprocessing tape. -/
namespace Foundations.ThresholdVESSNormalize
open SigabaNeo Cslib ThresholdVESSBitPlan ThresholdVESSSimSchedule ThresholdVESSSimLaw
open ThresholdVESSBoardTape (Job)
variable {q P N d k : ℕ} [Fact q.Prime] [NeZero P]
abbrev Source (N k d : ℕ) := Unit ⊕ (Fin N ⊕ Job k N d)
abbrev Target (N d : ℕ) := Bool × Coord N d
def data {G : Type} (g : G) (pk : Fin N → G) (B : Board G N k d) : Source N k d → G
  | .inl _ => g
  | .inr (.inl i) => pk i
  | .inr (.inr (.inl j)) => B.commitment j
  | .inr (.inr (.inr (i,j,z))) => if z then (B.ciphertext i j).2 else (B.ciphertext i j).1
def board {G : Type} (v : Source N k d → G) : Board G N k d :=
  ⟨fun i j => (v (.inr (.inr (.inr (i,j,false)))),v (.inr (.inr (.inr (i,j,true))))),fun j => v (.inr (.inr (.inl j)))⟩

def normalized {G : Type} [AddCommGroup G] [Module (ZMod q) G] (x : Fin N → ZMod q) (v : Source N k d → G)
    (z : Target N d) :=
  let g := v (.inl ())
  let y := statement g (fun i => v (.inr (.inl i))) x (board v) z.2.1
  if z.1 then leftBase g y z.2.2 else rightBase y z.2.2

theorem natural {G J : Type} [AddCommGroup G] [AddCommGroup J] [Module (ZMod q) G] [Module (ZMod q) J]
    (f : G →ₗ[ZMod q] J) (x : Fin N → ZMod q) (v : Source N k d → G) (z : Target N d) :
    f (normalized x v z)=normalized x (f ∘ v) z := by
  have foldMap (a : Fin d → G) : f (fold d a)=fold d (f ∘ a) := (fold_linear f.toAddMonoidHom d a).symm
  rcases z with ⟨first,br,h⟩
  rcases br with ⟨⟨i,j⟩,s⟩|i
  · cases s <;> cases first <;> cases h <;> simp [normalized,statement,bitStatement,board,data,leftBase,rightBase,coord,
      ElGamalStatementSigma.choices,Function.comp_def]
  · cases first <;> cases h <;> simp [normalized,statement,board,leftBase,rightBase,coord,link,expected,foldMap,Function.comp_def]

noncomputable def form (x : Fin N → ZMod q) (i : Fin (count (Target N d))) : Fin (count (Source N k d)) → ZMod q :=
  normalized x (fun j : Source N k d => Pi.single (idx _ j) 1) ((idx _).symm i)

def combine {G : Type} [AddCommGroup G] [Module (ZMod q) G] {n : ℕ} (v : Fin n → G) :
    (Fin n → ZMod q) →ₗ[ZMod q] G where
  toFun y := ∑ j,y j • v j
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum,smul_smul]

theorem expand {G : Type} [AddCommGroup G] [Module (ZMod q) G] (x : Fin N → ZMod q) (v : Source N k d → G)
    (i : Fin (count (Target N d))) :
    (∑ j,form (k:=k) x i j • v ((idx _).symm j))=normalized x v ((idx _).symm i) := by
  let f := combine (q:=q) (v ∘ (idx _).symm)
  have e : (f ∘ (fun j : Source N k d => Pi.single (idx _ j) 1))=v := by
    funext j
    simp [f,combine,Function.comp_def,Pi.single_apply,ite_smul]
  change f (normalized x _ _)=_
  rw [natural,e]

variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)]
theorem modular (x : Fin N → ZMod q) (v : Source N k d → Additive H) (i : Fin (count (Target N d))) :
    ThresholdVESSLinearTape.evaluate (form (k:=k) x i) (fun j => (v ((idx _).symm j)).toMul.val)=
      (normalized x v ((idx _).symm i)).toMul.val := by
  rw [←expand x v i]
  unfold ThresholdVESSLinearTape.evaluate
  change _=Subtype.val (Additive.toMul (∑ j,form (k:=k) x i j • v ((idx _).symm j)))
  rw [toMul_sum]
  rw [show ∀ f : Fin (count (Source N k d)) → H,(∏ j,f j).val=∏ j,(f j).val from fun f => map_prod H.subtype f Finset.univ]
  apply Finset.prod_congr rfl;intro j _
  exact (congrArg Subtype.val (ThresholdVESSBoardProof.scalar H _ (v ((idx _).symm j)).toMul)).symm

end Foundations.ThresholdVESSNormalize
