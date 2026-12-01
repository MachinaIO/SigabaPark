import Definitions.Def_Foundations_BonehBoyenOnlineSchedule

/-! # Constructing all BB signing slots from public q-SDH powers
For each occurrence u in the scheduled list, erase one copy of u before
multiplying the linear factors. Evaluating these shorter public polynomials
needs only the generator and the first Q-1 challenge powers. A separate
uniform scalar blinds the commitment. No challenge exponent is used by
the slot-building algorithm.
-/
namespace Foundations.BonehBoyen.PublicSchedule
open SigabaNeo Cslib
variable {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]

theorem coefficient_length (us : List F) : (ExceptionalSchedule.coefficients us).length=us.length+1 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases he : ExceptionalSchedule.coefficients us with
    | nil => rw [he] at ih;simp at ih
    | cons c cs =>
      simp [ExceptionalSchedule.coefficients,he,ExceptionalSchedule.mulLinear]
      rw [he] at ih;simp at ih;omega

theorem evaluate (a : F) (B : G) (cs : List F) (i n : ℕ) (enough : cs.length≤n) :
    combine cs (PolynomialOracle.powers a B i n)=(a^i*evalPoly a cs) • B := by
  induction cs generalizing i n with
  | nil => cases PolynomialOracle.powers a B i n <;> simp [combine,evalPoly]
  | cons c cs ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      have grow : PolynomialOracle.powers a B i (n+1)=a^i • B :: PolynomialOracle.powers a B (i+1) n := by
        simp only [PolynomialOracle.powers,List.range_succ_eq_map,List.map_cons,List.map_map,
          Nat.add_zero,List.cons.injEq,true_and]
        congr 1;funext j;rw [Function.comp_apply,show i+j.succ=i+1+j by omega]
      rw [grow,combine,ih _ _ (by simpa using enough),smul_smul,←add_smul,evalPoly,pow_succ]
      congr 1;ring

def slots (us : List F) (blind : F) (ps : List G) := us.map fun u =>
  (u,blind • combine (ExceptionalSchedule.coefficients (us.erase u)) ps)

theorem slot_law (a blind : F) (B : G) (us : List F) (good : -a∉us) :
    slots us blind (PolynomialOracle.powers a B 0 us.length) =
      RootSchedule.slots a (blind*ExceptionalSchedule.value us a) B us := by
  apply List.map_congr_left
  intro u hu
  have size : (ExceptionalSchedule.coefficients (us.erase u)).length ≤ us.length := by
    rw [coefficient_length,List.length_erase_of_mem hu]
    have pos := List.length_pos_of_mem hu
    omega
  have perm := List.perm_cons_erase hu
  have split : ExceptionalSchedule.value us a=(a+u)*ExceptionalSchedule.value (us.erase u) a := by
    have e := (perm.map (fun x => a+x)).prod_eq
    simpa only [ExceptionalSchedule.value,List.map_cons,List.prod_cons] using e
  have nz : a+u≠0 := by
    intro h
    have e : -a=u := by linear_combination -h
    exact good (e ▸ hu)
  simp only [evaluate a B _ _ _ size,pow_zero,one_mul,ExceptionalSchedule.eval_roots,smul_smul]
  rw [split]
  congr 2
  field_simp [nz]

theorem adaptive (p : Signature.Params) (a δ blind : F) (B : G) (us : List F) (good : -a∉us)
    (read : Word → F) (enc : F × G → Word) (ex : Bool) (hδ : δ≠0) (pk : Word) (A : Machine 1) :
    A.runWith (RootSchedule.oracle p (slots us blind (PolynomialOracle.powers a B 0 us.length)) ex δ read enc)
      (encodeTuple [Signature.paramsWord p,pk]) [] =
    A.runWith (RootSchedule.reference p us ex a δ (blind*ExceptionalSchedule.value us a) B read enc)
      (encodeTuple [Signature.paramsWord p,pk]) [] := by
  rw [slot_law a blind B us good]
  exact RootSchedule.transcript p us ex a δ _ hδ B read enc pk A 

end Foundations.BonehBoyen.PublicSchedule
