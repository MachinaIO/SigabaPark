import Definitions.Def_Foundations_NumberKit
import Definitions.Def_Foundations_KeyExchange
import Definitions.Def_Foundations_TDF
import Definitions.Def_Foundations_RevocationTreeCipherCall
import Definitions.Def_Foundations_HashSign_SignMachine
import Definitions.Def_Foundations_GlueP_Bounded

/-! # Anonymous key exchange from a one-way trapdoor function
Boneh–Shoup §10.2.1, pp. 401–402. Alice runs key generation and inversion.
Bob samples the domain, evaluates the public function, and retains the sampled
preimage. The reduction only replaces the public parameter frame seen by the
eavesdropper. The bounds include parsing, framing and component descriptions.
-/
namespace Foundations.TrapdoorExchange
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP GGMHM
abbrev Wd := List Bool

def budget (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig) :=
  40*((TDF.paramsWord p).length + (KeyExchange.paramsWord q).length +
    (I.machine TDF.Alg.keyGen).time + (I.machine TDF.Alg.samp).time + (I.machine TDF.Alg.eval).time + 1)

def reframeP (target : Wd) (N : ℕ) : Prog 42 :=
  putW 4 target ⨾ frmL 41 N [4,2,3]
noncomputable def reframe (target : Wd) (N : ℕ) := parseM [1,2,3] (reframeP target N) N N
theorem reframe_flags (target : Wd) (N : ℕ) : (reframeP target N).LoopFree ∧ (reframeP target N).CoinFree :=
  ⟨⟨loopFree_putW ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (cf_frmL ..)⟩
theorem reframe_cost (target : Wd) (N : ℕ) : (reframe target N).cost ≤ KM*(100*N+target.length+100)^2 := by
  apply (cost_parseM_le [1,2,3] (reframe_flags target N).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [reframeP,pcount,pcount_putW,pcount_frmL];omega
theorem reframe_run (target old a b : Wd) (N : ℕ) (h : 10*(target.length+old.length+a.length+b.length+1) ≤ N) :
    (reframe target N).run (encodeTuple [old,a,b]) = PMF.pure (encodeTuple [target,a,b]) := by
  rw [reframe,run_parseM _ (by unfold Reserved;decide) _ (reframe_flags ..).1 (reframe_flags ..).2 _ _ [old,a,b] rfl (by simp;omega) (by simp [encodeTuple_cons,encodeTuple_nil];omega)]
  simp only [reframeP,run_seq,run_putW]
  rw [run_frmL 41 N [4,2,3] _ (by decide) (by decide) (by simp [ld,updApp,clrL,encodeTuple_cons,encodeTuple_nil];omega)]
  simp [ld,updApp,clrL]

def samplePrepP (target : Wd) (N : ℕ) : Prog 42 :=
  putW 4 target ⨾ .prim (.copy 3 2) ⨾ frmL 5 N [4,2] ⨾ frmL 41 N [5,3]
noncomputable def samplePrep (target : Wd) (N : ℕ) := parseM [1,2] (samplePrepP target N) N N
theorem samplePrep_flags (target : Wd) (N : ℕ) : (samplePrepP target N).LoopFree ∧ (samplePrepP target N).CoinFree :=
  ⟨⟨loopFree_putW ..,trivial,lf_frmL ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (rfl) (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..)))⟩
theorem samplePrep_cost (target : Wd) (N : ℕ) : (samplePrep target N).cost ≤ KM*(100*N+target.length+100)^2 := by
  apply (cost_parseM_le [1,2] (samplePrep_flags target N).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [samplePrepP,pcount,pcount_putW,pcount_frmL];omega
theorem samplePrep_run (target old pk : Wd) (N : ℕ) (h : 10*(target.length+old.length+pk.length+1) ≤ N) :
    (samplePrep target N).run (encodeTuple [old,pk]) = PMF.pure (encodeTuple [encodeTuple [target,pk],pk]) := by
  rw [samplePrep,run_parseM _ (by unfold Reserved;decide) _ (samplePrep_flags ..).1 (samplePrep_flags ..).2 _ _ [old,pk] rfl (by simp;omega) (by simp [encodeTuple_cons,encodeTuple_nil];omega)]
  simp only [samplePrepP,run_seq,run_putW,run_prim,Prim.apply]
  rw [run_frmL_full 5 N [4,2] _ (by decide) (by decide) (by simp [ld,updApp];omega)]
  rw [run_frmL 41 N [5,3] _ (by decide) (by decide) (by simp [ld,updApp,clrL,encodeTuple_cons,encodeTuple_nil];omega)]
  simp [ld,updApp,clrL]

def evalPrepP (target : Wd) (N : ℕ) : Prog 42 :=
  putW 4 target ⨾ .prim (.copy 3 1) ⨾ frmL 5 N [4,2,1] ⨾ frmL 41 N [5,3]
noncomputable def evalPrep (target : Wd) (N : ℕ) := parseM [1,2] (evalPrepP target N) N N
theorem evalPrep_flags (target : Wd) (N : ℕ) : (evalPrepP target N).LoopFree ∧ (evalPrepP target N).CoinFree :=
  ⟨⟨loopFree_putW ..,trivial,lf_frmL ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (rfl) (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..)))⟩
theorem evalPrep_cost (target : Wd) (N : ℕ) : (evalPrep target N).cost ≤ KM*(100*N+target.length+100)^2 := by
  apply (cost_parseM_le [1,2] (evalPrep_flags target N).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [evalPrepP,pcount,pcount_putW,pcount_frmL];omega
theorem evalPrep_run (target x pk : Wd) (N : ℕ) (h : 10*(target.length+x.length+pk.length+1) ≤ N) :
    (evalPrep target N).run (encodeTuple [x,pk]) = PMF.pure (encodeTuple [encodeTuple [target,pk,x],x]) := by
  rw [evalPrep,run_parseM _ (by unfold Reserved;decide) _ (evalPrep_flags ..).1 (evalPrep_flags ..).2 _ _ [x,pk] rfl (by simp;omega) (by simp [encodeTuple_cons,encodeTuple_nil];omega)]
  simp only [evalPrepP,run_seq,run_putW,run_prim,Prim.apply]
  rw [run_frmL_full 5 N [4,2,1] _ (by decide) (by decide) (by simp [ld,updApp];omega)]
  rw [run_frmL 41 N [5,3] _ (by decide) (by decide) (by simp [ld,updApp,clrL,encodeTuple_cons,encodeTuple_nil];omega)]
  simp [ld,updApp,clrL]

noncomputable def firstMove (p : TDF.Params) (I : Impl TDF.sig) :=
  (GlueP.wordMP (encodeTuple [TDF.paramsWord p])).andThenLin (I.machine TDF.Alg.keyGen)

noncomputable def lastMove (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig) :=
  (reframe (TDF.paramsWord p) (budget p q I)).andThenLin (I.machine TDF.Alg.invert)

noncomputable def bobMove (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig) :=
  let N := budget p q I
  let S := RevocationTree.Call.single (I.machine TDF.Alg.samp)
  let F := RevocationTree.Call.single (I.machine TDF.Alg.eval)
  (samplePrep (TDF.paramsWord p) N).andThenLin ((Carry.onFirst S N).andThenLin
    ((evalPrep (TDF.paramsWord p) N).andThenLin (Carry.onFirst F N)))

noncomputable def impl (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig) : Impl KeyExchange.sig where
  machine i := if i=KeyExchange.Alg.alice1 then firstMove p I else
    if i=KeyExchange.Alg.bob then bobMove p q I else lastMove p q I
  deterministic i h := by
    fin_cases i <;> contradiction

theorem alice1 (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig) :
    out2 (impl p q I) KeyExchange.Alg.alice1 (KeyExchange.paramsWord q) [] = TDF.keyGen p I := by
  simp only [out2,Impl.run,TDF.keyGen,impl,ite_true,firstMove,Machine.run_andThenLin,GlueP.run_wordMP,PMF.pure_bind]
  rfl

theorem alice2 (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig) (sk y : Wd)
    (hk : sk.length ≤ (I.machine TDF.Alg.keyGen).time) (hy : y.length ≤ (I.machine TDF.Alg.eval).time) :
    out1 (impl p q I) KeyExchange.Alg.alice2 (KeyExchange.paramsWord q) [sk,y] = TDF.invert p I sk y := by
  have hr := reframe_run (TDF.paramsWord p) (KeyExchange.paramsWord q) sk y (budget p q I) (by unfold budget;omega)
  simp only [out1,Impl.run,TDF.invert]
  change (((lastMove p q I).run _).map _).map _ = _
  rw [lastMove,Machine.run_andThenLin,hr,PMF.pure_bind]
  rfl

theorem single_samp (p : TDF.Params) (I : Impl TDF.sig) (pk : Wd) :
    (RevocationTree.Call.single (I.machine TDF.Alg.samp)).run (encodeTuple [TDF.paramsWord p,pk]) = TDF.samp p I pk := by
  rw [RevocationTree.Call.single_run,TDF.samp,Glue.out1_eq_map _ _ rfl]

theorem single_eval (p : TDF.Params) (I : Impl TDF.sig) (pk x : Wd) :
    (RevocationTree.Call.single (I.machine TDF.Alg.eval)).run (encodeTuple [TDF.paramsWord p,pk,x]) = TDF.eval p I pk x := by
  rw [RevocationTree.Call.single_run,TDF.eval,Glue.out1_eq_map _ _ rfl]

private theorem pair_law (u : Wd) (B C D E : Machine) (z : Wd) (sp : PMF Wd)
    (ev : Wd → PMF Wd) (r t : Wd → Wd)
    (hb : B.run u = PMF.pure z)
    (hc : C.run z = sp.map r)
    (hd : ∀ x ∈ sp.support, D.run (r x) = PMF.pure (t x))
    (he : ∀ x ∈ sp.support, E.run (t x) = (ev x).map (fun y => encodeTuple [y,x])) :
    ((((B.andThenLin (C.andThenLin (D.andThenLin E))).run u).map (decodeTuple 2)).map
        (fun o => (o.getD 0 [], o.getD 1 []))) =
      sp.bind (fun x => (ev x).map (fun y => (y,x))) := by
  rw [Machine.run_andThenLin,hb,PMF.pure_bind,Machine.run_andThenLin,hc,PMF.bind_map,PMF.map_bind,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  simp only [Function.comp_apply]
  rw [Machine.run_andThenLin,hd x hx,PMF.pure_bind,he x hx,PMF.map_comp,PMF.map_comp]
  congr 1
  funext y
  simp only [Function.comp_apply,show 2 = [y,x].length from rfl,decodeTuple_encodeTuple]
  rfl

theorem bob (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig) (pk : Wd)
    (hk : pk.length ≤ (I.machine TDF.Alg.keyGen).time) :
    out2 (impl p q I) KeyExchange.Alg.bob (KeyExchange.paramsWord q) [pk] =
      (TDF.samp p I pk).bind fun x => (TDF.eval p I pk x).map fun y => (y,x) := by
  let N := budget p q I
  let tp := TDF.paramsWord p
  let S := RevocationTree.Call.single (I.machine TDF.Alg.samp)
  let F := RevocationTree.Call.single (I.machine TDF.Alg.eval)
  apply pair_law _ (samplePrep tp N) (Carry.onFirst S N) (evalPrep tp N) (Carry.onFirst F N)
    (encodeTuple [encodeTuple [tp,pk],pk]) _ _ (fun x => encodeTuple [x,pk]) (fun x => encodeTuple [encodeTuple [tp,pk,x],x])
  · apply samplePrep_run; dsimp [tp,N,budget]; omega
  · rw [SchnorrM.SchnorrImpl.frame_append,Carry.run_onFirst _ _ _ _ (by simp [N,tp,budget,encodeTuple_cons,encodeTuple_nil];omega)]
    rw [show S.run (encodeTuple [tp,pk]) = TDF.samp p I pk from single_samp ..]
    rfl
  · intro x hx
    have hl := ElGamalR.length_out1_le I TDF.Alg.samp (TDF.paramsWord p) [pk] x hx
    apply evalPrep_run; dsimp [tp,N,budget];omega
  · intro x hx
    have hl := ElGamalR.length_out1_le I TDF.Alg.samp (TDF.paramsWord p) [pk] x hx
    rw [SchnorrM.SchnorrImpl.frame_append,Carry.run_onFirst _ _ _ _ (by simp [N,tp,budget,encodeTuple_cons,encodeTuple_nil];omega)]
    rw [show F.run (encodeTuple [tp,pk,x]) = TDF.eval p I pk x from single_eval ..]
    rfl

theorem keySizes (p : TDF.Params) (I : Impl TDF.sig) (k : Wd × Wd) (hk : k ∈ (TDF.keyGen p I).support) :
    k.1.length ≤ (I.machine TDF.Alg.keyGen).time ∧ k.2.length ≤ (I.machine TDF.Alg.keyGen).time := by
  simp only [TDF.keyGen,out2,Impl.run,PMF.map_comp,PMF.mem_support_map_iff,
    show (TDF.sig TDF.Alg.keyGen).outputs.length = 2 from rfl] at hk
  obtain ⟨w,hw,rfl⟩ := hk
  have ht := ElGamalM.length_le_time_of_mem _ _ w hw
  exact ⟨(ElGamalR.length_getD_decodeTuple 2 w).trans ht,(HashSignM.length_decode2_le w).trans ht⟩

def executeInstance (t : TDF.Instance) : KeyExchange.Execution := ⟨t.pk,t.y,t.x,t.x⟩

theorem execute (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig) (hc : TDF.Correct p I) :
    KeyExchange.execute q (impl p q I) = (TDF.draw p I).map executeInstance := by
  rw [KeyExchange.execute,alice1,TDF.draw,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  obtain ⟨hpk,hsk⟩ := keySizes _ _ _ hk
  rw [bob _ _ _ _ hpk,PMF.bind_bind,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  rw [PMF.bind_map,PMF.map_comp,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  have hlen := ElGamalR.length_out1_le I TDF.Alg.eval (TDF.paramsWord p) [k.1,x] y hy
  simp only [Function.comp_apply]
  rw [alice2 _ _ _ _ _ hsk hlen,← PMF.bind_pure_comp]
  conv_rhs => rw [← PMF.bind_const (TDF.invert p I k.2 y) (PMF.pure _)]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  have hm := (PMF.mem_support_bind_iff ..).mpr ⟨y,hy,ha⟩
  rw [(PMF.apply_eq_one_iff _ _).mp (hc.1 k.1 k.2 x hk hx), Set.mem_singleton_iff] at hm
  subst a
  rfl

noncomputable def reduce (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig) (A : Machine) :=
  (reframe (KeyExchange.paramsWord q) (budget p q I)).andThenLin A

def factor (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig) :=
  500000*(KM*(100*budget p q I+(KeyExchange.paramsWord q).length+100)^2)

theorem reduction_cost (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig) (A : Machine) :
    (reduce p q I A).cost ≤ factor p q I * A.cost :=
  (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (reframe_cost ..)))

theorem equal_game (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig) (hc : TDF.Correct p I)
    (A : Machine) : KeyExchange.keGame q (impl p q I) A = TDF.powGame id p I (reduce p q I A) := by
  rw [KeyExchange.keGame,execute p q I hc,PMF.bind_map,TDF.powGame]
  apply Probability.PMF.bind_congr_on_support
  intro t ht
  obtain ⟨k,hk,hh⟩ := (PMF.mem_support_bind_iff ..).mp ht
  obtain ⟨x,hx,hh'⟩ := (PMF.mem_support_bind_iff ..).mp hh
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hh'
  have hpk := (keySizes _ _ _ hk).1
  have hlen := ElGamalR.length_out1_le I TDF.Alg.eval (TDF.paramsWord p) [k.1,x] y hy
  rw [reduce,Machine.run_andThenLin,TDF.view,reframe_run _ _ _ _ _ (by dsimp [budget];omega),PMF.pure_bind]
  rfl

theorem agree (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig) (hc : TDF.Correct p I) :
    prob (KeyExchange.execute q (impl p q I)) (fun e => e.kA=e.kB) = 1 := by
  rw [execute p q I hc,prob,PMF.toOuterMeasure_map_apply]
  have hh : executeInstance ⁻¹' {e : KeyExchange.Execution | e.kA=e.kB} = Set.univ := by ext t;simp [executeInstance]
  rw [hh, ((TDF.draw p I).toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _), ENNReal.toReal_one]

def implementationBound (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig) :=
  let tp := TDF.paramsWord p
  let N := budget p q I
  let K := KM*(100*N+tp.length+100)^2
  let C := fun a b : ℕ => 500000*a*b
  let F := fun a : ℕ => Carry.onFirstFactor N*RevocationTree.Call.singleCost a
  C ((KM+6*3^42*65*241)*((encodeTuple [tp]).length+3)^2) (I.machine TDF.Alg.keyGen).cost +
    C K (C (F (I.machine TDF.Alg.samp).cost) (C K (F (I.machine TDF.Alg.eval).cost))) +
    C K (I.machine TDF.Alg.invert).cost

theorem implementation_cost (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig) :
    KeyExchange.cost (impl p q I) ≤ implementationBound p q I := by
  let tp := TDF.paramsWord p
  let N := budget p q I
  have start := (Machine.cost_andThenLin_le_mul (wordMP (encodeTuple [tp])) (I.machine TDF.Alg.keyGen)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cost_wordMP _)))
  have last := (Machine.cost_andThenLin_le_mul (reframe tp N) (I.machine TDF.Alg.invert)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (reframe_cost ..)))
  let F := fun a => RevocationTree.Call.single (I.machine a)
  have carried (a : TDF.Alg) : (Carry.onFirst (F a) N).cost ≤ Carry.onFirstFactor N*RevocationTree.Call.singleCost (I.machine a).cost :=
    (Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (RevocationTree.Call.single_cost ..))
  have ev := (Machine.cost_andThenLin_le_mul (evalPrep tp N) (Carry.onFirst (F TDF.Alg.eval) N)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (evalPrep_cost ..)) (carried _))
  have mid := (Machine.cost_andThenLin_le_mul (Carry.onFirst (F TDF.Alg.samp) N) _).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (carried _)) ev)
  have b := (Machine.cost_andThenLin_le_mul (samplePrep tp N) _).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (samplePrep_cost ..)) mid)
  have sum := Nat.add_le_add (Nat.add_le_add start b) last
  change (firstMove p I).time + (bobMove p q I).time + (lastMove p q I).time +
    ((firstMove p I).descLen + (bobMove p q I).descLen + (lastMove p q I).descLen) ≤ _
  calc _ = (firstMove p I).cost+(bobMove p q I).cost+(lastMove p q I).cost := by unfold Machine.cost;omega
       _ ≤ _ := sum

end Foundations.TrapdoorExchange
