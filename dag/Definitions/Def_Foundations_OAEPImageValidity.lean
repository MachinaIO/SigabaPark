import Definitions.Def_Foundations_HybridROMDomainMachine
import Definitions.Def_Foundations_TDF

/-! # Image validity for padded non-surjective trapdoor functions

Definition 10.2 permits an arbitrary inverse on non-images. Equation
(12.41) calls the inverse and unpadding without checking image validity.
Extending the ciphertext space by one tag bit preserves the honest image
and partial-inversion difficulty, while producing two representations that
give exactly the same result under the stated decryption algorithm.
This concerns the unrestricted TDF statement, including OAEP+ with general
TDFs. The construction does not give this obstruction for a permutation. -/
namespace Foundations.OAEPImageValidity
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP
abbrev W := List Bool
def tagged {X Y : Type} (F : X → Y) (x : X) := (false,F x)
def inverse {X Y : Type} (I : Y → X) (c : Bool × Y) := I c.2

theorem correct {X Y : Type} {F : X → Y} {I : Y → X} (h : Function.LeftInverse I F) :
    Function.LeftInverse (inverse I) (tagged F) := h

theorem nonimage {X Y : Type} (F : X → Y) (y : Y) : (true,y) ∉ Set.range (tagged F) := by
  rintro ⟨x,h⟩; have := congrArg Prod.fst h; contradiction

/-- Exact ROM law for every unpadding algorithm, including one issuing
further hash calls that read or update the shared table. -/
theorem decryption_alias {X Y M : Type} (I : Y → X) (U : X → ROM.Game M)
    (s : ROM.State) (y : Y) :
    (true,y) ≠ (false,y) ∧ U (inverse I (true,y)) s = U (inverse I (false,y)) s := by
  exact ⟨by simp,rfl⟩

/-- This is the one-challenge, one-decryption marginal of the game. The
state produced by honest encryption is passed unchanged to unpadding. -/
noncomputable def decision {Y : Type} [DecidableEq Y] (enc : Bool → PMF (Y × ROM.State))
    (dec : Bool × Y → ROM.Game Bool) (b : Bool) :=
  (enc b).bind fun c => if (true,c.1)=(false,c.1) then PMF.pure false
    else (dec (true,c.1) c.2).map Prod.fst

theorem distinguishing {X Y : Type} [DecidableEq Y] (enc : Bool → PMF (Y × ROM.State))
    (I : Y → X) (U : X → ROM.Game Bool)
    (honest : ∀ b c,c∈(enc b).support → (U (I c.1) c.2).map Prod.fst = PMF.pure b)
    (b : Bool) : decision enc (fun c => U (inverse I c)) b = PMF.pure b := by
  unfold decision
  simp only [Prod.mk.injEq,Bool.true_eq_false,false_and,↓reduceIte,inverse]
  calc _ = (enc b).bind (fun _ => PMF.pure b) := by
            apply Probability.PMF.bind_congr_on_support
            exact honest b
       _ = _ := by simp

/-- Prefix the image in the standard TDF view. The challenge and the public
key are runtime inputs. The machine contains only a fixed tag literal. -/
def tagP (n : ℕ) : Prog 42 := .prim (.cons 3 false) ⨾ frmL 41 (n+1) [1,2,3]
noncomputable def tagM (n : ℕ) := parseM [1,2,3] (tagP n) (n+1) n
theorem lf (n : ℕ) : (tagP n).LoopFree := ⟨trivial,lf_frmL ..⟩
theorem cf (n : ℕ) : (tagP n).CoinFree := EtMR.cf_seq2 rfl (cf_frmL ..)
theorem tag_run (n : ℕ) (p k y : W) (h : (encodeTuple [p,k,y]).length≤n) :
    (tagM n).run (encodeTuple [p,k,y])=PMF.pure (encodeTuple [p,k,false::y]) := by
  have len := h;rw [PRFMAC.length_three] at len
  rw [tagM,run_parseM _ (by unfold Reserved;decide) _ (lf n) (cf n) _ _ _ rfl _ h]
  · rw [tagP,run_seq,run_prim,run_frmL _ _ _ _ (by decide) (by decide) (by simp [ld,updApp,Prim.apply];omega)]
    simp [ld,updApp,Prim.apply]
  · simp;omega

noncomputable def solver (n : ℕ) (A : Machine) := (tagM n).andThenLin A
theorem solver_run (n : ℕ) (A : Machine) (p k y : W) (h : (encodeTuple [p,k,y]).length≤n) :
    (solver n A).run (encodeTuple [p,k,y])=A.run (encodeTuple [p,k,false::y]) := by
  rw [solver,Machine.run_andThenLin,tag_run _ _ _ _ h,PMF.pure_bind]

theorem same_partial_game (p : TDF.Params) (I : SigabaNeo.Impl TDF.sig) (n : ℕ) (A : Machine)
    (f : W → W) (fits : ∀ a∈(TDF.draw p I).support,(encodeTuple [TDF.paramsWord p,a.pk,a.y]).length≤n) :
    (TDF.draw p I).bind (fun a => ((solver n A).run (encodeTuple [TDF.paramsWord p,a.pk,a.y])).map
      (fun z => decide (z=f a.x))) =
    (TDF.draw p I).bind (fun a => (A.run (encodeTuple [TDF.paramsWord p,a.pk,false::a.y])).map
      (fun z => decide (z=f a.x))) := by
  apply Probability.PMF.bind_congr_on_support
  intro a ha; rw [solver_run _ _ _ _ _ (fits _ ha)]

theorem uniform : ∃ K : ℕ, ∀ n (A : Machine), (solver n A).cost ≤ K*(n+1)^2*A.cost := by
  refine ⟨500000*KM*100^2,?_⟩
  intro n A
  have h : (tagM n).cost ≤ KM*(100*(n+1))^2 := by
    apply (cost_parseM_le _ (lf n) _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [tagP,pcount,pcount_frmL];omega
  apply (Machine.cost_andThenLin_le_mul ..).trans
  calc _ ≤ 500000*(KM*(100*(n+1))^2)*A.cost := by gcongr
       _ = _ := by ring

end Foundations.OAEPImageValidity
