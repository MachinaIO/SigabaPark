import Definitions.Def_Foundations_CBCFixedInputs
import Definitions.Def_Foundations_HashExtensionPair

/-! # Coin fixing the native PRF experiment on exactly serialized binary inputs -/
namespace Foundations.CBCFixedView
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion HashComposeMachineView

def codec (m n : ℕ) : Codec (Block m) (Block n) where
  encodeQuery a := (0,PRF.funWord a)
  decodeQuery q := if q.2.length=m then some (PRF.wordFun m q.2) else none
  decodeQuery_eq_some_iff := by
    rintro ⟨o,w⟩ a
    obtain rfl : o=0 := Subsingleton.elim _ _
    by_cases hw : w.length=m
    · subst m
      simp only [ite_true,Option.some.injEq,Prod.mk.injEq,true_and]
      constructor
      · rintro rfl;exact PRF.funWord_wordFun _
      · intro e;exact (congrArg (PRF.wordFun w.length) e.symm).trans (PRF.wordFun_funWord _)
    · have ne : PRF.funWord a ≠ w := fun eq => hw (eq ▸ PRF.funWord_length a)
      simp [hw,ne]
  encodeReply _ := ⟨PRF.funWord,fun _ _ h => by simpa only [PRF.wordFun_funWord] using congrArg (PRF.wordFun n) h⟩

noncomputable def trees (m n : ℕ) (A : Machine 1) (x : W) :=
  let a := program (codec m n) A x
  (ProbOracleComp.coinLaw a).map (ProbOracleComp.fixCoins a)

theorem eval_oracle {m n : ℕ} (f : Block m → Block n) :
    (codec m n).wordOracle (fun z => (StateT.lift (PMF.pure (f z)) : StateT Unit PMF _)) =
      PRF.evalOracle m (PRF.applyFun f) := by
  funext q u
  by_cases h : q.2.length=m <;> simp [OracleCodec.wordOracle,codec,PRF.evalOracle,PRF.applyFun,h,StateT.lift,Functor.map,StateT.map,StateT.pure] <;> first | rfl | simp [StateT.lift,PMF.bind_pure_comp]

theorem coin (m n : ℕ) (A : Machine 1) (x : W) (f : Block m → Block n) :
    (A.runWith (PRF.evalOracle m (PRF.applyFun f)) x ()).map (fun z => accept z.1) =
      (trees m n A x).map (fun a => (transcript f a).1) := by
  rw [←eval_oracle]
  change output (codec m n) A x f=_
  rw [interpret_output,←ProbOracleComp.bind_interpret_fixCoins,trees,PMF.map_comp,← PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext ω
  exact pure_run _ _

theorem transfer (s κ m n : ℕ) (A : Machine 1) (F : PMF (Block m → Block n)) :
    let p := PRFMAC.prfParams s κ m n
    outputsOne (PRF.prfExp p (F.map PRF.applyFun) A) =
      prob (experiment (trees m n A (PRF.paramsWord p)) F) (·=true) := by
  dsimp only
  rw [HashExtensionPair.obs,PRF.prfExp,PMF.bind_map,PMF.map_bind]
  apply congrArg (fun d : PMF Bool => prob d (·=true))
  apply congrArg (PMF.bind F)
  funext f
  exact coin m n A _ f

theorem smooth (n L : ℕ) (hn : 0<n) (A : Machine 1) (x : W) :
    let D := trees (n*(L+1)) n A x
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Block (n*(L+1)) → Block n)
    let e := CBCFixedInputs.embed (L:=L) hn
    |prob (experiment D (U.map (fun g => cbcMacFinite g ∘ e))) (·=true) -
      prob (experiment D V) (·=true)| ≤ (A.time:ℝ)^2*((L+1:ℕ):ℝ)^2/(2*2^n) := by
  let D := trees (n*(L+1)) n A x
  let e := CBCFixedInputs.embed (L:=L) hn
  have adm (a : Tree (CBCInput n (L+1)) (Block n)) (ha : (D.map (forward e)) a ≠ 0) : CBCAdmissible A.time a := by
    have mem := (PMF.mem_support_iff _ _).2 ha
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
    obtain ⟨ω,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    exact CBCFixedInputs.admissible hn _ A.time (fun g => by rw [←HashComposeTrace.erases];simpa using clock (codec _ _) A x ω g)
  have b := CBCSharpAdaptive.adaptive n A.time (L+1) _ adm
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  have real : cbcRealSuccess n (L+1) (D.map (forward e)) =
      prob (experiment D (U.map (fun g => cbcMacFinite g ∘ e))) (·=true) := by
    change _ = prob (experiment D _) _
    have transport := forward_real e (U.map cbcMacFinite) D
    simp only [PMF.map_comp,Function.comp_def] at transport
    calc _ = prob (experiment (D.map (forward e)) (U.map cbcMacFinite)) (·=true) := by
           rw [experiment,PMF.bind_map,CarterWegman.prob_true];rfl
         _ = _ := congrArg (fun d : PMF Bool => prob d (·=true)) transport
  have ideal : cbcIdealSuccess n (L+1) (D.map (forward e)) =
      prob (experiment D (Probability.PMF.uniformOfFintype (Block (n*(L+1)) → Block n))) (·=true) := by
    rw [←forward_ideal e D,experiment,CarterWegman.prob_true]
    rfl
  rw [real,ideal] at b
  exact b

end Foundations.CBCFixedView
