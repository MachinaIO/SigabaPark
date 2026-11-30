import Definitions.Def_Foundations_ThresholdGSResponsePort
import Definitions.Def_Foundations_Impl_GenericThresholdDec

/-! Full GS decryption-vector simulation for modular subgroups. Each permitted
request makes one ordinary host call, then runs the addressed tape at every
server. The rejection path returns an empty word at every position. -/
namespace Foundations.ThresholdGSVectorGame
open SigabaNeo Cslib Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull ThresholdGSReduction
open ThresholdGSResponsePort (port input)
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)
abbrev Word := List Bool
variable {M C D K : Type} [DecidableEq D]

def serialize (w : ℕ) (x : Fin N → Option H) :=
  encodeTuple ((List.finRange N).map fun i => ((x i).map (fun z => ThresholdRSAUnitTape.word w z.val)).getD [])

noncomputable def vector (w b : ℕ) (v : H) (u : Option H) (ys : L → ZMod q) : PMF Word :=
  match u with
  | none => PMF.pure (serialize H w (fun _ : Fin N => none))
  | some z => (Threshold.seqPMF ((List.finRange N).map fun i =>
      (port p L num i w b).M.run (input L num w b v.val z.val ys))).map encodeTuple

theorem vector_run (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (order : ∀ v : H,v^q=1) (v : H) (u : Option H) (ys : L → ZMod q) :
    vector H p L num w b v u ys =
      PMF.pure (serialize H w (fun i => u.map (fun z => publicShares p L v z ys i))) := by
  cases u with
  | none => rfl
  | some z =>
    have hv : v.val^q=1 := congrArg Subtype.val (order v)
    have eq (i : Fin N) : (publicShares p L v z ys i).val=publicShares p L v.val z.val ys i := by
      change H.subtype (publicShares p L v z ys i)=_
      simp only [publicShares,interpolateGroup,map_prod,map_pow]
      apply Finset.prod_congr rfl
      intro j _
      cases j <;> rfl
    simp only [vector,ThresholdGSResponsePort.run p L num _ w b hw hn hb _ _ hv ys,serialize,
      Option.map_some,Option.getD_some,eq]
    let f := fun i => ThresholdRSAUnitTape.word w (publicShares p L v.val z.val ys i)
    simpa only [List.map_map,Function.comp_def,PMF.pure_map,f] using congrArg (PMF.map encodeTuple) (GenericThresholdDec.seq_pure ((List.finRange N).map f))

theorem vector_budget (w b : ℕ) :
    (∑ i : Fin N,(port p L num i w b).M.cost) ≤ N*ThresholdGSResponsePort.budget w b m := by
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ThresholdGSResponsePort.cost p L num i w b)

abbrev WAdv (H : Subgroup (ZMod P)ˣ) (L : Finset (Fin N)) (M C D : Type) :=
  H → (Fin N → H) → (L → ZMod q) → ProbOracleComp (Repl (M:=M) (D:=D) H C Word) Bool

def project (w : ℕ) (z : Q M H C D) :
    ProbOracleComp (Repl (M:=M) (D:=D) H C (Fin N → Option H)) (Repl H C Word z) :=
  match z with
  | .inl a => ProbOracleComp.query (spec:=Repl (M:=M) (D:=D) H C (Fin N → Option H)) (.inl a)
  | .inr a => serialize H w <$> ProbOracleComp.query (spec:=Repl (M:=M) (D:=D) H C (Fin N → Option H)) (.inr a)

noncomputable def compiled (w b : ℕ) (ys : L → ZMod q)
    (O : (z : Q M H C D) → StateT (Finset D) PMF (Repl H C (Option H) z)) :
    (z : Q M H C D) → StateT (Finset D) PMF (Repl H C Word z)
  | .inl x,s => O (.inl x) s
  | .inr (ct,d),s => (O (.inr (ct,d)) s).bind fun z =>
      (vector H p L num w b ct.1 z.1 ys).map (fun a => (a,z.2))

theorem adaptive (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (order : ∀ v : H,v^q=1) (hL : L.card=p.threshold)
    (c : ThresholdElGamalFull.Cipher H M C K) (tag : H → D → H) (g : H) (A : WAdv (q:=q) H L M C D) (bit : Bool) :
    let val := validTag (q:=q) g tag
    let hosted := fun (pk : H) (ys : L → ZMod q) (a : ZMod q) =>
      compiled H p L num w b ys (oracle (q:=q) c tag val g pk bit none (fun v => some (power v a)))
    ((Probability.PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (Probability.PMF.uniformOfFintype (Shamir.Randomness p)).bind fun r =>
        let pk := power g a
        let ys := fun j : L => Shamir.share p r 0 j
        ProbOracleComp.runWith (hosted pk ys a) (A pk (publicShares p L g pk ys) ys) ∅) =
      threshold p L c tag val g (fun pk vk ys => ProbOracleComp.simulate (project H w) (A pk vk ys)) bit := by
  intro val hosted
  let B : Adv q L H M C D := fun pk vk ys => ProbOracleComp.simulate (project H w) (A pk vk ys)
  rw [← reduction_law p L hL c tag val g order B bit]
  unfold ordinary
  apply Probability.PMF.bind_congr_on_support
  intro a _
  let pk := power g a
  let O := oracle (q:=q) c tag val g pk bit none (fun v => some (power v a))
  rw [ThresholdGSReduction.reduction,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample]
  simp only [ProbComp.eval_uniform,PMF.bind_map,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support
  intro r _
  let ys := fun j : L => Shamir.share p r 0 j
  rw [ProbOracleComp.runWith_simulate]
  change _ = ProbOracleComp.runWith _ (ProbOracleComp.simulate (project H w) _) _
  rw [ProbOracleComp.runWith_simulate]
  congr 1
  funext z s
  let O' := fun (z : Q M H C D) => ProbOracleComp.runWith O (ThresholdGSReduction.handler p L ys z)
  change compiled H p L num w b ys O z s = ProbOracleComp.runWith O' (project H w z) s
  cases z with
  | inl x =>
    exact ((ProbOracleComp.runWith_query O' (.inl x) s).trans (ProbOracleComp.runWith_query O (.inl x) s)).symm
  | inr x =>
    obtain ⟨ct,d⟩ := x
    let z : Q M H C D := .inr (ct,d)
    let f := fun (u : Option H) (i : Fin N) => u.map (fun z => publicShares p L ct.1 z ys i)
    change _ = ProbOracleComp.runWith O' (serialize H w <$> ProbOracleComp.query z) s
    symm
    refine (ProbOracleComp.runWith_map O' (serialize H w) (ProbOracleComp.query z) s).trans ?_
    refine (congrArg (PMF.map (Prod.map (serialize H w) id)) (ProbOracleComp.runWith_query O' z s)).trans ?_
    change PMF.map _ (ProbOracleComp.runWith O (f <$> ProbOracleComp.query z) s) = _
    refine (congrArg (PMF.map (Prod.map (serialize H w) id)) (ProbOracleComp.runWith_map O f (ProbOracleComp.query z) s)).trans ?_
    refine (congrArg (fun ν => PMF.map (Prod.map (serialize H w) id) (PMF.map (Prod.map f id) ν)) (ProbOracleComp.runWith_query O z s)).trans ?_
    let μ : PMF (Option H × Finset D) := O z s
    have mapped : (μ.map (Prod.map f id)).map (Prod.map (serialize H w) id) =
        μ.map (fun a => (serialize H w (f a.1),a.2)) := PMF.map_comp _ _ _
    refine mapped.trans ?_
    change _ = (μ.bind fun a => (vector H p L num w b ct.1 a.1 ys).map (fun t => (t,a.2)))
    rw [← PMF.bind_pure_comp]
    apply congrArg (PMF.bind μ)
    funext a
    rw [vector_run H p L num w b hw hn hb order ct.1 a.1 ys, PMF.pure_map]
    rfl

end Foundations.ThresholdGSVectorGame
