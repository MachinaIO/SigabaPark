import Definitions.Def_Foundations_PrimeShamirTapeBudget
import Definitions.Def_Foundations_ThresholdElGamalFull

/-! Products of modular powers for threshold reconstruction. The program consumes
a list of group elements, performs modular exponentiation for each public
coefficient, and returns the accumulated product as one fixed-width word. -/
namespace Foundations.ThresholdPowerProductTape
open SigabaNeo SigabaNeo.Tape Prog Cslib SigabaNeo.Lattices.Algo ModArith
variable {p : ℕ} [NeZero p]

def reg : Fin 28 → Fin 29 := Fin.castSucc
def core : Prog 29 := Prog.map reg powModP
def step (w : ℕ) (e : List Bool) : Prog 29 :=
  .prim (.clear 1) ⨾ NumberKit.moveN 1 28 w ⨾ putW 2 e ⨾ core ⨾ .prim (.copy 4 0)
def steps (w : ℕ) : List (List Bool) → Prog 29
  | [] => nop 4
  | e::es => step w e ⨾ steps w es
def setup (w p : ℕ) : Prog 29 :=
  .prim (.copy 28 0) ⨾ putW 3 (toBits w p) ⨾ putW 4 (toBits w 1)
def program (w p : ℕ) (es : List (List Bool)) := setup w p ⨾ steps w es
def words (w : ℕ) (xs : List (ZMod p)) := (xs.map (fun a => toBits w a.val)).flatten

def product : List (List Bool) → List (ZMod p) → ZMod p
  | e::es,a::as => a^(val e)*product es as
  | _,_ => 1

def Ready (w : ℕ) (xs : List (ZMod p)) (acc : ZMod p) (s : Store 29) :=
  s 28=words w xs ∧ s 3=toBits w p ∧ s 4=toBits w acc.val ∧ ∀ i : Fin 28, 5 ≤ i.val → s (reg i)=[]

theorem step_law {w : ℕ} (hw : 2*p≤2^w) (e : List Bool) (a acc : ZMod p) (xs : List (ZMod p)) (s : Store 29)
    (h : Ready w (a::xs) acc s) : Ready w xs (acc*a^(val e)) (run (step w e) s) := by
  obtain ⟨hin,hm,hacc,hc⟩ := h
  let t := Function.update (Function.update (Function.update (Function.update s (1:Fin 29) []) 1
    (toBits w a.val)) 28 (words w xs)) 2 e
  have eqt : run (step w e) s = run (.prim (.copy 4 0)) (run core t) := by
    simp [step,run_seq,run_prim,Prim.apply,NumberKit.run_moveN (by decide : (1:Fin 29)≠28),
      run_putW,hin,words,t]
  have vp : p<2^w := by have := NeZero.pos p; omega
  have mw : toBits w p ≠ [] := by intro he; have := congrArg List.length he; simp at this; subst w; simp at vp; have := NeZero.pos p; omega
  have rt (i : Fin 28) (hi : 5 ≤ i.val) : t (reg i)=[] := by
    have ne (j : Fin 29) (hj : j.val<5 ∨ j.val=28) : reg i≠j := by
      intro he; have ht := congrArg Fin.val he; change i.val=j.val at ht; have := i.isLt; omega
    simp [t,Function.update_of_ne,ne _ (by decide : (1:Fin 29).val<5 ∨ _),
      ne _ (by decide : (28:Fin 29).val<5 ∨ _),ne _ (by decide : (2:Fin 29).val<5 ∨ _),hc i hi]
  have eqc := run_map_powModP (u := reg) (Fin.castSucc_injective _) t rt
    (by simp [reg,t,hm]) (by simp [reg,t,hacc,hm]) (by simpa [reg,t,hm] using mw)
    (by simpa [reg,t,hm,toBits_lt_val vp,toBits_lt_val (a.val_lt.trans vp)] using a.val_lt)
    (by simpa [reg,t,hm,hacc,toBits_lt_val vp,toBits_lt_val (acc.val_lt.trans vp)] using acc.val_lt)
    (by simpa [reg,t,hm,toBits_lt_val vp] using hw)
  rw [eqt]
  change Ready _ _ _ (Function.update (run (Prog.map reg powModP) t) 4 ((run (Prog.map reg powModP) t) 0))
  rw [eqc]
  refine ⟨by simp [reg,t],by simpa [reg,t] using hm,?_,?_⟩
  · have hpow : (a^val e).val=a.val^(val e)%p := by
      rw [← ZMod.val_natCast p,Nat.cast_pow,ZMod.natCast_zmod_val]
    simp [reg,t,hm,hacc,powModW,toBits_lt_val vp,toBits_lt_val (acc.val_lt.trans vp),
      toBits_lt_val (a.val_lt.trans vp),ZMod.val_mul,hpow,Nat.mul_mod_mod]
  · intro i hi
    have h0 : reg i≠reg 0 := by intro he; have := Fin.castSucc_injective _ he; subst i; contradiction
    have h4 : reg i≠4 := by intro he; have hh := congrArg Fin.val he; change i.val=4 at hh; omega
    simpa [Function.update_of_ne h0,Function.update_of_ne h4] using rt i hi

theorem steps_law {w : ℕ} (hw : 2*p≤2^w) (es : List (List Bool)) (xs : List (ZMod p))
    (hl : es.length=xs.length) (acc : ZMod p) (s : Store 29) (h : Ready w xs acc s) :
    run (steps w es) s 4=toBits w (acc*product es xs).val := by
  induction es generalizing xs acc s with
  | nil => cases xs <;> simp_all [steps,run_nop,product,Ready]
  | cons e es ih =>
    cases xs with
    | nil => simp at hl
    | cons a xs =>
      rw [steps,run_seq,ih _ (by simpa using hl) _ _ (step_law hw e a acc xs s h),product,mul_assoc]

theorem flags (w p : ℕ) (es : List (List Bool)) : (program w p es).WF ∧ (program w p es).CoinFree := by
  have st : (steps w es).WF ∧ (steps w es).CoinFree := by
    induction es with
    | nil => exact ⟨trivial,rfl⟩
    | cons e es ih =>
      refine ⟨⟨⟨trivial,NumberKit.wf_moveN ..,wf_putW ..,?_,trivial⟩,ih.1⟩,?_⟩
      · exact WF.map (Fin.castSucc_injective _) wf_powModP
      · have c := Prog.coinFree_mapP reg (DHM.coinFree_of_noGrow noGrow_powModP)
        have m := NumberKit.coinFree_moveN (1:Fin 29) 28 w
        have e' := coinFree_putW (2:Fin 29) e
        simpa [steps,step,core,CoinFree,coinFreeB] using And.intro (And.intro m ⟨e',c⟩) ih.2
  refine ⟨⟨⟨trivial,wf_putW ..,wf_putW ..⟩,st.1⟩,?_⟩
  have a := coinFree_putW (3:Fin 29) (toBits w p)
  have b := coinFree_putW (4:Fin 29) (toBits w 1)
  simpa [program,setup,CoinFree,coinFreeB] using And.intro (And.intro a b) st.2

noncomputable def machine (w p : ℕ) (es : List (List Bool)) :=
  (program w p es).toMachine 0 4 (es.length*w)

theorem law {w : ℕ} (hp : 1<p) (hw : 2*p≤2^w) (es : List (List Bool)) (xs : List (ZMod p))
    (hl : es.length=xs.length) :
    (machine w p es).run (words w xs) = PMF.pure (toBits w (product es xs).val) := by
  have len : (words w xs).length=es.length*w := by simp [words,List.length_flatten,Function.comp_def,hl]
  have hf := flags w p es
  rw [machine,run_toMachine _ hf.1 _ _ _ _ len.le,law_eq_run_of_coinFree _ hf.2,PMF.pure_map]
  simp only [program,run_seq]
  have h1 : (1:ZMod p).val=1 := by rw [ZMod.val_one_eq_one_mod p,Nat.mod_eq_of_lt hp]
  have h : Ready w xs 1 (run (setup w p) (inputStore 0 (words w xs))) := by
    simp only [Ready,setup,run_seq,run_prim,Prim.apply,run_putW]
    refine ⟨by simp [inputStore],by simp,by simp [h1],?_⟩
    intro i hi
    have ne (j : Fin 29) (hj : j.val<5 ∨ j.val=28) : reg i≠j := by
      intro he; have ht := congrArg Fin.val he; change i.val=j.val at ht; have := i.isLt; omega
    simp [inputStore,ne _ (by decide : (0:Fin 29).val<5 ∨ _),ne _ (by decide : (3:Fin 29).val<5 ∨ _),
      ne _ (by decide : (4:Fin 29).val<5 ∨ _),ne _ (by decide : (28:Fin 29).val<5 ∨ _)]
  simpa using congrArg PMF.pure (steps_law hw es xs hl 1 _ h)

end Foundations.ThresholdPowerProductTape
