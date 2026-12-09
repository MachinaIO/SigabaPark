import Definitions.Def_Foundations_GlueP_Bounded
import Definitions.Def_Foundations_ID
namespace Foundations.PasswordMoves
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM GlueP GGMHM ElGamalM
abbrev W := List Bool
def firstP (a : ℕ) : Prog 42 := dropL 0 a ⨾ .prim (.copy 41 0) ⨾ .prim (.snoc 41 false)
def decideP (a : ℕ) : Prog 42 := dropL 0 a ⨾ .ifBit 0 (putW 41 (frame [true])) (putW 41 (frame [false]))
def paramLen (p : ID.Params) := (frame (ID.paramsWord p)).length
noncomputable def first (p : ID.Params) (n : ℕ) :=
  boundedM (firstP (paramLen p)) (paramLen p + 2*n+1)
noncomputable def lastProver := wordMP (frame [])
noncomputable def lastVerifier (p : ID.Params) (m : ℕ) :=
  boundedM (decideP (paramLen p + 2*m+2)) (paramLen p + 2*m+3)

theorem shapeFirst (a : ℕ) : (firstP a).LoopFree ∧ (firstP a).CoinFree := by
  exact ⟨⟨lf_dropL ..,trivial,trivial⟩,by simpa [firstP,Prog.CoinFree,Prog.coinFreeB] using cf_dropL (0 : Fin 42) a⟩

theorem shapeDecision (a : ℕ) : (decideP a).LoopFree ∧ (decideP a).CoinFree := by
  refine ⟨⟨lf_dropL ..,loopFree_putW ..,loopFree_putW ..⟩,?_⟩
  have h := cf_dropL (0 : Fin 42) a
  have t := coinFree_putW (41 : Fin 42) (frame [true])
  have f := coinFree_putW (41 : Fin 42) (frame [false])
  simp only [Prog.CoinFree] at *
  simp only [decideP,Prog.coinFreeB,h,t,f,Bool.true_and]

theorem run_first (p : ID.Params) (sk : W) (n : ℕ) (hn : sk.length = n) :
    (first p n).run (encodeTuple [ID.paramsWord p, sk]) = PMF.pure (encodeTuple [sk,[]]) := by
  rw [first,run_boundedM _ (shapeFirst _).1 (shapeFirst _).2, List.take_of_length_le]
  · simp [firstP,run_seq, run_dropL,run_prim,Prim.apply,inputStore,encodeTuple_cons,
      encodeTuple_nil,paramLen]
  · simp [encodeTuple_cons,encodeTuple_nil,paramLen,hn]; omega

theorem run_response (x : W) : lastProver.run x = PMF.pure (encodeTuple [[]]) := run_wordMP _ _

theorem run_decision (p : ID.Params) (vk z : W) (m : ℕ) (hm : vk.length = m) (b : Bool) :
    (lastVerifier p m).run (encodeTuple [ID.paramsWord p,vk,encBit b,z]) =
      PMF.pure (encodeTuple [encBit b]) := by
  let u := frame (ID.paramsWord p) ++ frame vk ++ [true]
  have hl : u.length = paramLen p+2*m+2 := by simp [u,paramLen,hm]; omega
  have he : encodeTuple [ID.paramsWord p,vk,encBit b,z] = u ++ b :: false :: frame z := by
    simp [encodeTuple_cons,encodeTuple_nil,u,encBit,frame,List.append_assoc]
  rw [lastVerifier,run_boundedM _ (shapeDecision _).1 (shapeDecision _).2,he]
  have hi : paramLen p+2*m+3+1 = u.length+2 := by omega
  rw [hi,List.take_append,← hl]
  simp [decideP,run_seq,run_dropL,run_ifBit,run_putW,inputStore, encBit,encodeTuple_single,
    List.take_of_length_le (show u.length ≤ u.length+2 by omega)]
  cases b <;> rfl

theorem costs (p : ID.Params) (n m : ℕ) :
    (first p n).cost ≤ (KM + 6*3^42*65*241) * (2*paramLen p+2*n+6)^2 ∧
    lastProver.cost ≤ (KM + 6*3^42*65*241) * 4^2 ∧
    (lastVerifier p m).cost ≤ (KM + 6*3^42*65*241) * (2*paramLen p+4*m+20)^2 := by
  refine ⟨(cost_boundedM_le _ (shapeFirst _).1 _).trans ?_,cost_wordMP _,(cost_boundedM_le _ (shapeDecision _).1 _).trans ?_⟩ <;>
    apply Nat.mul_le_mul_left <;> apply Nat.pow_le_pow_left <;>
    simp [firstP,decideP,pcount,pcount_dropL,pcount_putW] <;> omega

def duplicate (n : ℕ) : Prog 42 := .prim (.copy 1 38) ⨾ frmL 41 n [1,38]
noncomputable def draw (p : ID.Params) (n : ℕ) := parseCM [1] n (duplicate n)
  ((ID.paramsWord p).length+1) (paramLen p)
noncomputable def gen (p : ID.Params) (n : ℕ) (hash : Machine) :=
  (draw p n).andThenLin (Carry.onFirst hash (4*n+2))

theorem dupShape (n : ℕ) : (duplicate n).LoopFree ∧ (duplicate n).CoinFree := by
  exact ⟨⟨trivial,lf_frmL ..⟩, by simpa [duplicate,Prog.CoinFree,Prog.coinFreeB] using cf_frmL (41 : Fin 42) n [1,38]⟩

theorem run_draw (p : ID.Params) (n : ℕ) : (draw p n).run (encodeTuple [ID.paramsWord p]) =
    (uniformWord n).map fun sk => encodeTuple [sk,sk] := by
  rw [draw,run_parseCM _ (by unfold Reserved; decide) _ _ (dupShape _).1 (dupShape _).2 _ _ _ rfl
    (by simp) (by simp [paramLen,encodeTuple_single])]
  apply Cslib.Probability.PMF.map_congr_on_support
  intro c hc
  have hl := Cslib.BitString.length_of_mem_support_uniformList hc
  rw [duplicate,run_seq,run_prim,run_frmL _ _ _ _ (by decide) (by decide)]
  · simp [Prim.apply,ld,updApp]
  · simp [Prim.apply,hl]

theorem run_gen (p : ID.Params) (n : ℕ) (hash : Machine) (digest : W → W)
    (law : ∀ w, w.length = n → hash.run w = PMF.pure (digest w)) :
    (gen p n hash).run (encodeTuple [ID.paramsWord p]) =
    (uniformWord n).map fun sk => encodeTuple [digest sk,sk] := by
  rw [gen,Machine.run_andThenLin,run_draw,PMF.bind_map]
  change ((uniformWord n).bind _) = _
  rw [show (uniformWord n).map (fun sk => encodeTuple [digest sk,sk]) =
     (uniformWord n).bind (fun sk => PMF.pure (encodeTuple [digest sk,sk])) from rfl]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro sk hs
  have hl := Cslib.BitString.length_of_mem_support_uniformList hs
  simp only [Function.comp_apply,encodeTuple_cons,encodeTuple_nil,List.append_nil]
  rw [Carry.run_onFirst _ _ _ _ (by simp [hl]; omega),law sk hl, PMF.pure_map]

end Foundations.PasswordMoves
