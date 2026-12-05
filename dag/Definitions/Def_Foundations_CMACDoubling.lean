import Definitions.Def_Foundations_CMACRawBridge
import Definitions.Def_Foundations_HashAuthMachine

/-! # Binary CMAC subkey schedule, Boneh–Shoup Table 6.1
Words are transmitted most significant bit first. A set leading bit adds
the reduction mask after shifting left. The AES-128 mask ends in 10000111. -/
namespace Foundations.CMACDoubling
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM
abbrev W := List Bool

def aesMask := List.replicate 120 false ++ [true,false,false,false,false,true,true,true]

def double (r x : W) : W :=
  let shifted := x.tail ++ [false]
  if hd x then OTP.xorWord shifted r else shifted

def keys (r x : W) (b : Bool) := if b then double r x else double r (double r x)

def step (r : W) (i o : Fin 42) : Prog 42 :=
  .prim (.copy o i) ⨾ .prim (.tail o) ⨾ .prim (.snoc o false) ⨾
    .ifBit i (putW 40 r ⨾ .prim (.carry OTP.xorOp o 40)) (nop o)

theorem flags (r : W) (i o : Fin 42) : (step r i o).LoopFree ∧ (step r i o).CoinFree := by
  refine ⟨⟨trivial,trivial,trivial,⟨loopFree_putW ..,trivial⟩,trivial⟩,?_⟩
  have h := coinFree_putW (40:Fin 42) r
  simp only [CoinFree] at *
  simp [step,coinFreeB,h,nop]

theorem step_law (r : W) (i o : Fin 42) (ne : i≠o) (hi : i≠40) (ho : o≠40) (s : Store 42) :
    (step r i o).run s o = double r (s i) ∧
      ∀ j, j≠o → j≠40 → (step r i o).run s j=s j := by
  have fold (a b : W) : (carryOp OTP.xorOp a b).2=OTP.xorWord a b := rfl
  simp only [step,run_seq,run_prim,Prim.apply,run_ifBit,run_putW,run_nop,Function.update_self,
    Function.update_of_ne ne,Function.update_of_ne ho]
  cases h : hd (s i) <;> simp [double,h,fold,Function.update_apply,ho] <;>
    intro j hj hj' <;> simp [hj,hj']

theorem width (r x : W) (hx : x≠[]) : (double r x).length=x.length := by
  cases x with
  | nil => contradiction
  | cons b w => cases b <;> simp [double,hd]

def after (r : W) (n : ℕ) : Prog 42 := step r 0 1 ⨾ step r 1 2 ⨾ frmL 41 n [1,2]

theorem after_flags (r : W) (n : ℕ) : (after r n).LoopFree ∧ (after r n).CoinFree :=
  ⟨⟨(flags ..).1,(flags ..).1,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (flags ..).2
    (SchnorrM.SchnorrImpl.cf_seq (flags ..).2 (cf_frmL ..))⟩

theorem after_law (r x : W) (hn : x≠[]) :
    (after r x.length).run (inputStore 0 x) 41=encodeTuple [keys r x true,keys r x false] := by
  let s := inputStore (0:Fin 42) x
  let t := (step r 0 1).run s
  let u := (step r 1 2).run t
  obtain ⟨h1,g1⟩ := step_law r 0 1 (by decide) (by decide) (by decide) s
  obtain ⟨h2,g2⟩ := step_law r 1 2 (by decide) (by decide) (by decide) t
  change t 1=double r x at h1
  change u 2=double r (t 1) at h2
  rw [h1] at h2
  have hu1 : u 1=t 1 := g2 1 (by decide) (by decide)
  have hz : u 41=[] := (g2 41 (by decide) (by decide)).trans (g1 41 (by decide) (by decide))
  have l1 := width r x hn
  have ne : double r x ≠ [] := fun h => hn (List.length_eq_zero_iff.mp (by simpa [h] using l1.symm))
  have l2 := width r (double r x) ne
  change (frmL 41 x.length [1,2]).run u 41=_
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp_all)]
  simp [hu1,h1,h2,hz,keys]

noncomputable def machine (G : Machine) (r : W) (n : ℕ) : Machine :=
  (HashAuthMachine.decoded G).andThenLin (boundedM (after r n) n)

theorem schedule (G : Machine) (r x job : W) (hn : x≠[]) (call : G.run job=PMF.pure (encodeTuple [x])) :
    (machine G r x.length).run job = PMF.pure (encodeTuple [keys r x true,keys r x false]) := by
  rw [machine,Machine.run_andThenLin,HashAuthMachine.run_decoded,call,PMF.pure_map,
    PRFMAC.dec1_encodeTuple_single,PMF.pure_bind,run_boundedM _ (after_flags ..).1 (after_flags ..).2,
    List.take_of_length_le (by omega),after_law r x hn]

end Foundations.CMACDoubling
