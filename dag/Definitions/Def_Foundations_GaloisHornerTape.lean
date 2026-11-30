import Definitions.Def_Foundations_GaloisPolynomial

namespace Foundations.GaloisHornerTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GaloisBinary GlueP ElGamalM GGMHM
open GaloisMultiplyTape (step advance)
def round (n : ℕ) : Prog 42 :=
  putW 1 [] ⨾ mvL 1 9 128 ⨾ .prim (.carry OTP.xorOp 1 41) ⨾ .prim (.copy 2 8) ⨾ GaloisMultiplyTape.program n
def program (n q : ℕ) : Prog 42 := putW 41 (List.replicate 128 false) ⨾ rep 41 (round n) q
def wireBound (q : ℕ) := 260*(q+1)
noncomputable def machine (q : ℕ) := parseM [8,9] (program 128 q) (wireBound q) (wireBound q)

theorem other (s : Store 42) (j : Fin 42) (h : j=8 ∨ j=9) : step.run s j = s j := by
  have adv (t : Store 42) : advance.run t j = t j := by
    simp only [advance,run_seq,run_putW,run_ifBit,run_prim]
    rw [run_mvL (by decide)]
    rcases h with rfl|rfl <;> split <;> simp [Prim.apply,Prog.nop]
  simp only [step,run_seq,adv,run_ifBit,run_prim,Prim.apply]
  rcases h with rfl|rfl <;> split <;> simp [Prim.apply,Prog.nop]

theorem loop_other (n : ℕ) (s : Store 42) (j : Fin 42) (hj : j=8 ∨ j=9) :
    (rep 41 step n).run s j = s j := by
  induction n generalizing s with
  | zero => simp [rep,Prog.nop,run_prim,Prim.apply]
  | succ n ih => rw [rep,run_seq,ih,other _ _ hj]

def update (key acc block : W) := product (OTP.xorWord block acc) key

theorem round_run (s : Store 42) (key acc block rest : W) (hk : s 8=key)
    (hi : s 9=block++rest) (ha : s 41=acc) (hb : block.length=128) :
    let u := (round key.length).run s
    u 8=key ∧ u 9=rest ∧ u 41=update key acc block := by
  dsimp only
  simp only [round,GaloisMultiplyTape.program,run_seq,run_putW,run_prim]
  rw [run_mvL (by decide)]
  rw [loop_other _ _ 8 (Or.inl rfl),loop_other _ _ 9 (Or.inr rfl)]
  rw [GaloisMultiplyTape.run_loop key _ (by simp [Prim.apply,hk]) (by simp)]
  simp [update,product,Prim.apply,hk,hi,ha,List.take_left' hb,List.drop_left' hb,OTP.xorWord]

def fold (key : W) (acc : W) (xs : List W) := xs.foldl (update key) acc

theorem fold_run (s : Store 42) (key acc : W) (xs : List W) (hk : s 8=key) (hi : s 9=xs.flatten)
    (ha : s 41=acc) (hxs : ∀ x ∈ xs, x.length=128) :
    (rep 41 (round key.length) xs.length).run s 41 = fold key acc xs := by
  induction xs generalizing acc s with
  | nil => exact ha
  | cons b bs ih =>
    obtain ⟨hk',hi',ha'⟩ := round_run s key acc b bs.flatten hk hi ha (hxs b (by simp))
    rw [List.length_cons,rep,run_seq,ih _ _ hk' hi' ha' (by intro x h; exact hxs x (by simp [h]))]
    rfl

theorem shape (n q : ℕ) : (program n q).LoopFree ∧ (program n q).CoinFree := by
  have lr : (round n).LoopFree :=
    ⟨loopFree_putW ..,lf_mvL ..,trivial,trivial,(GaloisMultiplyTape.shape n).1⟩
  have cr : (round n).CoinFree := by
    simp only [round,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true_iff]
    exact ⟨coinFree_putW ..,cf_mvL ..,trivial,trivial,(GaloisMultiplyTape.shape n).2⟩
  refine ⟨⟨loopFree_putW ..,lf_rep _ lr _⟩,?_⟩
  simp only [program,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true_iff]
  exact ⟨coinFree_putW ..,cf_rep _ cr _⟩

theorem flat_length (xs : List W) (h : ∀ x ∈ xs, x.length=128) : xs.flatten.length=128*xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp [h a (by simp),ih (by intro x hx; exact h x (by simp [hx]))]; omega

theorem law (key : W) (xs : List W) (hk : key.length=128) (hxs : ∀ x ∈ xs, x.length=128) :
    (machine xs.length).run (encodeTuple [key,xs.flatten]) = PMF.pure (fold key (List.replicate 128 false) xs) := by
  have hl := flat_length xs hxs
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> unfold wireBound <;> omega)
    (by simp [GGM.length_encodeTuple',wireBound,hk,hl]; omega)]
  apply congrArg PMF.pure
  simp only [program,run_seq,run_putW]
  rw [show round 128 = round key.length from congrArg round hk.symm]
  exact fold_run _ key (List.replicate 128 false) xs (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp) hxs

theorem cost (q : ℕ) : (machine q).cost ≤ GGMHM.KM*(42000*(q+1))^2 := by
  apply (cost_parseM_le [8,9] (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [program,round,GaloisMultiplyTape.program,step,advance,pcount,pcount_putW,pcount_rep,
    pcount_mvL,mask,Prog.nop,wireBound]; omega

end Foundations.GaloisHornerTape
