import Definitions.Def_Foundations_CounterToken
/-! Boneh–Shoup Theorem 18.4, p. 735. On input a framed private state followed by a fixed-width token, keep both the old state and the candidate successor state until the comparison. The result is a decision bit followed by the selected private state. -/
namespace Foundations.CounterCheck
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing MultiTapeTM GlueP GGMHM ElGamalM
open SchnorrM.SchnorrImpl
abbrev Word := List Bool
def preP (s m : ℕ) : Prog 42 := rd 1 s [] ⨾ .prim (.copy 2 1) ⨾ frmN 41 1 s ⨾ mvL 41 0 m ⨾ mvL 41 2 s
def postP (s m : ℕ) : Prog 42 := rd 1 (2*m+1+s) [] ⨾ DHM.unframeN 2 1 m ⨾ mvL 3 0 m ⨾ .prim (.eq 2 3 4) ⨾
  .ifBit 4 (.prim (.snoc 41 true) ⨾ mvL 41 1 s) (.prim (.snoc 41 false) ⨾ mvL 41 0 s)
def preCap (s m : ℕ) := 2*s+1+m
def carryCap (s m : ℕ) := 3*s+1+m
def postCap (s m : ℕ) := 2*(2*m+1+s)+1+m+s
noncomputable def pre (s m : ℕ) := boundedM (preP s m) (preCap s m)
noncomputable def post (s m : ℕ) := boundedM (postP s m) (postCap s m)
noncomputable def check (p : PRF.Params) (I : Impl PRF.sig) :=
  let s := p.inLen+p.keyLen
  (pre s p.outLen).andThenLin ((Carry.onFirst (CounterToken.issue p I) (carryCap s p.outLen)).andThenLin (post s p.outLen))

theorem pre_shape (s m : ℕ) : (preP s m).LoopFree ∧ (preP s m).CoinFree := by
  exact ⟨⟨lf_rd ..,trivial,lf_frmN ..,lf_mvL ..,lf_mvL ..⟩,
    cf_seq (cf_rd ..) (cf_seq rfl (cf_seq (cf_frmN ..) (cf_seq (cf_mvL ..) (cf_mvL ..))))⟩
theorem post_shape (s m : ℕ) : (postP s m).LoopFree ∧ (postP s m).CoinFree := by
  refine ⟨⟨lf_rd ..,DHM.lf_unframeN ..,lf_mvL ..,trivial,⟨trivial,lf_mvL ..⟩,trivial,lf_mvL ..⟩,?_⟩
  unfold postP
  apply cf_seq (cf_rd ..);apply cf_seq (DHM.cf_unframeN ..);apply cf_seq (cf_mvL ..);apply cf_seq (show (Prog.prim (.eq (2:Fin 42) 3 4)).CoinFree from rfl)
  have a := cf_mvL (41:Fin 42) 1 s
  have b := cf_mvL (41:Fin 42) 0 s
  simp only [CoinFree] at *;simp [coinFreeB,a,b]

theorem pre_run (s m : ℕ) (st g : Word) (hs : st.length=s) (hg : g.length=m) :
    (pre s m).run (frame st ++ g) = PMF.pure (frame st ++ (g ++ st)) := by
  rw [pre,run_boundedM _ (pre_shape ..).1 (pre_shape ..).2,List.take_of_length_le (by simp [preCap,hs,hg])]
  rw [preP,run_seq,run_rd (show (1:Fin 42)≠0 by decide) _ st g [] (by simp [inputStore]) _ hs]
  subst s; subst m
  simp [run_seq,run_prim,Prim.apply,run_frmN (show (41:Fin 42)≠1 by decide),inputStore,
    run_mvL (show (41:Fin 42)≠0 by decide),run_mvL (show (41:Fin 42)≠2 by decide),List.append_assoc]

theorem post_run (s m : ℕ) (old new g z : Word) (ho : old.length=s) (hn : new.length=s)
    (hg : g.length=m) (hz : z.length=m) :
    (post s m).run (frame (frame z ++ new) ++ (g ++ old)) =
      PMF.pure (decide (z=g) :: (if z=g then new else old)) := by
  have hl : (frame z ++ new).length=2*m+1+s := by simp [hz,hn]
  rw [post,run_boundedM _ (post_shape ..).1 (post_shape ..).2,List.take_of_length_le (by simp [postCap,ho,hn,hg,hz];omega)]
  rw [postP,run_seq,run_rd (show (1:Fin 42)≠0 by decide) _ (frame z ++ new) (g++old) [] (by simp [inputStore]) _ hl,
    run_seq,← hz,DHM.run_unframeN (show (2:Fin 42)≠1 by decide) z new _ (by simp [inputStore])]
  subst s; subst m
  have tn : new.take old.length=new := List.take_of_length_le hn.le
  have tg : (g++old).take z.length=g := by rw [hz,List.take_left]
  have dg : (g++old).drop z.length=old := by rw [hz,List.drop_left]
  by_cases hit : z=g <;>
    simp [run_seq,run_prim,Prim.apply,run_ifBit,inputStore,run_mvL (show (3:Fin 42)≠0 by decide),
      run_mvL (show (41:Fin 42)≠1 by decide),run_mvL (show (41:Fin 42)≠0 by decide),hit,tn,tg,dg,hz,hd]

theorem law (p : PRF.Params) (I : Impl PRF.sig) (hf : PRF.WellFormed p I) (k g : Word) (i : ℕ)
    (hk : k.length=p.keyLen) (hg : g.length=p.outLen) :
    let old := toBits p.inLen i ++ k
    let new := toBits p.inLen (i+1) ++ k
    (check p I).run (frame old ++ g) = (PRF.eval p I k (toBits p.inLen i)).map
      (fun z => decide (z=g)::(if z=g then new else old)) := by
  dsimp only
  have ho : (toBits p.inLen i ++ k).length=p.inLen+p.keyLen := by simp [hk]
  have hn : (toBits p.inLen (i+1) ++ k).length=p.inLen+p.keyLen := by simp [hk]
  rw [check,Machine.run_andThenLin,pre_run _ _ _ _ ho hg,PMF.pure_bind,Machine.run_andThenLin,
    Carry.run_onFirst _ _ _ _ (by simp [carryCap,hk,hg];omega),CounterToken.law _ _ _ _ hk,PMF.map_comp,PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro z hz
  exact post_run _ _ _ _ _ _ ho hn hg (hf _ _ hk (by simp) z hz)

def wire (n count : ℕ) := (GGMHM.KM+6*3^42*65*241)*(n+count+2)^2
def bound (p : PRF.Params) (c : ℕ) :=
  let s := p.inLen+p.keyLen
  let m := p.outLen
  500000*wire (preCap s m) (preP s m).pcount*
    (500000*(Carry.onFirstFactor (carryCap s m)*CounterToken.bound p c)*wire (postCap s m) (postP s m).pcount)
theorem cost (p : PRF.Params) (I : Impl PRF.sig) : (check p I).cost ≤ bound p (I.machine PRF.Alg.eval).cost := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_boundedM_le _ (pre_shape ..).1 _))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (CounterToken.cost ..))))
    (cost_boundedM_le _ (post_shape ..).1 _)
end Foundations.CounterCheck
