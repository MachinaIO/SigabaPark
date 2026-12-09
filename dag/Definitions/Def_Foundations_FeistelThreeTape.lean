import Definitions.Def_Foundations_FeistelWireTape

namespace Foundations.FeistelThreeTape
open SigabaNeo Cslib Crypto.LubyRackoff FeistelThreeGame

noncomputable def mode (u s k n : ℕ) (I : Impl PRF.sig) (rev : Bool) :=
  let pp := BlockCipher.paramsWord (bcParams u k n)
  let R := FeistelRoundTape.machine s k n I
  (FeistelWireTape.preM pp k n rev).andThenLin
    (R.andThenLin (R.andThenLin (R.andThenLin (FeistelWireTape.postM pp k n rev))))

noncomputable def impl (u s k n : ℕ) (I : Impl PRF.sig) : Impl BlockCipher.sig where
  machine a := mode u s k n I (decide (a=BlockCipher.Alg.dec))
  deterministic := by
    intro a _
    obtain ⟨h₁,h₂⟩ := FeistelWireTape.deterministic (BlockCipher.paramsWord (bcParams u k n)) k n (decide (a=BlockCipher.Alg.dec))
    have h := FeistelRoundTape.det s k n I
    exact Carry.deterministic_andThenLin _ _ h₁ (Carry.deterministic_andThenLin _ _ h
      (Carry.deterministic_andThenLin _ _ h (Carry.deterministic_andThenLin _ _ h h₂)))

def pairWord {n : ℕ} (p : BitString n × BitString n) := PRF.funWord p.1 ++ PRF.funWord p.2

theorem run (u s k n : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (params s k n) I)
    (a b c : BitString k) (l r : BitString n) (rev : Bool) :
    let pp := BlockCipher.paramsWord (bcParams u k n)
    let f := round s k n I
    let perm := feistel3 (f a) (f b) (f c)
    (mode u s k n I rev).run (encodeTuple [pp, PRF.funWord a ++ PRF.funWord b ++ PRF.funWord c,
      pairWord (l,r)]) = PMF.pure (encodeTuple [pairWord (if rev then perm.symm (l,r) else perm (l,r))]) := by
  dsimp only [mode,pairWord]
  rw [Machine.run_andThenLin,FeistelWireTape.pre_law _ _ _ _ _ _ _ _ _ (PRF.funWord_length _)
    (PRF.funWord_length _) (PRF.funWord_length _) (PRF.funWord_length _) (PRF.funWord_length _),PMF.pure_bind]
  cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    repeat' rw [Machine.run_andThenLin,FeistelRoundTape.law _ _ _ _ hf,PMF.pure_bind]
  all_goals rw [FeistelWireTape.post_law _ _ _ _ _ _ _ _ _ (PRF.funWord_length _)
    (PRF.funWord_length _) (PRF.funWord_length _) (PRF.funWord_length _) (PRF.funWord_length _)]
  · rfl
  · rfl

private theorem splitWord (a b : ℕ) (x : List Bool) (hx : x.length=a+b) :
    ∃ (l : BitString a) (r : BitString b), x=PRF.funWord l ++ PRF.funWord r := by
  have hl : (x.take a).length = a := by simp [hx]
  have hr : (x.drop a).length = b := by simp [hx]
  refine ⟨PRF.wordFun a (x.take a), PRF.wordFun b (x.drop a),?_⟩
  have recover (z : List Bool) (d : ℕ) (h : z.length=d) : PRF.funWord (PRF.wordFun d z)=z :=
    h ▸ PRF.funWord_wordFun z
  rw [recover _ _ hl,recover _ _ hr,List.take_append_drop]

theorem correct (u s k n : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (params s k n) I) :
    BlockCipher.Correct (bcParams u k n) (impl u s k n I) := by
  intro K x hk hx
  change K.length = 3*k at hk
  obtain ⟨ab,c,hK⟩ := splitWord (k+k) k K (by omega)
  obtain ⟨a,b,hab⟩ := splitWord k k (PRF.funWord ab) (PRF.funWord_length _)
  obtain ⟨l,r,hx'⟩ := splitWord n n x hx
  rw [hab] at hK
  subst K
  subst x
  let f := round s k n I
  let perm := feistel3 (f a) (f b) (f c)
  let v := perm (l,r)
  have encRule : BlockCipher.enc (bcParams u k n) (impl u s k n I)
      (PRF.funWord a ++ PRF.funWord b ++ PRF.funWord c) (pairWord (l,r)) = PMF.pure (pairWord v) := by
    rw [BlockCipher.enc,Glue.out1_eq_map _ _ rfl]
    change PMF.map _ ((mode u s k n I false).run _) = _
    rw [run _ _ _ _ _ hf a b c l r false,PMF.pure_map]
    simp [PRFMAC.dec1_encodeTuple_single,v,perm,f]
  have decRule : BlockCipher.dec (bcParams u k n) (impl u s k n I)
      (PRF.funWord a ++ PRF.funWord b ++ PRF.funWord c) (pairWord v) = PMF.pure (pairWord (l,r)) := by
    rw [BlockCipher.dec,Glue.out1_eq_map _ _ rfl]
    change PMF.map _ ((mode u s k n I true).run _) = _
    rw [run _ _ _ _ _ hf a b c v.1 v.2 true,PMF.pure_map]
    simp [PRFMAC.dec1_encodeTuple_single,v,perm,f]
  unfold pairWord at encRule decRule
  constructor
  · intro y hy
    rw [encRule,PMF.support_pure,Set.mem_singleton_iff] at hy
    simp [hy,pairWord,PRF.funWord_length,bcParams]
  · unfold BlockCipher.decryptLaw
    rw [encRule,PMF.pure_bind,decRule]
    exact PMF.pure_apply_self _

def budget (u s k n f : ℕ) :=
  let W := FeistelWireTape.costBound (BlockCipher.paramsWord (bcParams u k n)) k n
  let R := FeistelRoundTape.budget s k n f
  500000*W*(500000*R*(500000*R*(500000*R*W)))

theorem cost (u s k n : ℕ) (I : Impl PRF.sig) :
    BlockCipher.cost (impl u s k n I) ≤ 2*budget u s k n (I.machine PRF.Alg.eval).cost := by
  have step {M N : Machine} {a b : ℕ} (ha : M.cost ≤ a) (hb : N.cost ≤ b) :
      (M.andThenLin N).cost ≤ 500000*a*b :=
    (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb)
  have hm (rev : Bool) : (mode u s k n I rev).cost ≤ budget u s k n (I.machine PRF.Alg.eval).cost := by
    obtain ⟨hp,hq⟩ := FeistelWireTape.costs (BlockCipher.paramsWord (bcParams u k n)) k n rev
    have h := FeistelRoundTape.cost s k n I
    exact step hp (step h (step h (step h hq)))
  have he := hm (decide (BlockCipher.Alg.enc=BlockCipher.Alg.dec))
  have hd := hm (decide (BlockCipher.Alg.dec=BlockCipher.Alg.dec))
  simp only [BlockCipher.cost,impl,Machine.cost] at *
  omega

end Foundations.FeistelThreeTape
