import Definitions.Def_Foundations_ThresholdBLSCalls
import Definitions.Def_Foundations_CramerShoup_RouteSemantics

/-! A bounded two-stage threshold adversary. Its first output selects a roster, dimension
and coalition and carries an auxiliary word into the second clocked machine. -/
namespace Foundations.ThresholdBLSSource
open SigabaNeo Turing Cslib Pairing ThresholdBLSLinear ThresholdBLSOracle ThresholdBLSSecurity
open SigabaNeo.Lattices.Algo

structure Limits where
  roster : ℕ
  dimension : ℕ

structure Adversary where
  select : Machine
  attack : Machine 2

structure Choice where
  n : ℕ
  d : ℕ
  bits : W
  state : W
  deriving DecidableEq

def Choice.word (x : Choice) := encodeTuple [List.replicate x.n true,List.replicate x.d true,x.bits,x.state]

def fields : ℕ → W → List W
  | 0,_ => []
  | k+1,w => (CSM.peel w).1 :: fields k (CSM.peel w).2

theorem fields_tuple (xs : List W) : fields xs.length (encodeTuple xs)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (CSM.peel (MultiTapeTM.frame x ++ encodeTuple xs)).1 :: fields xs.length (CSM.peel (MultiTapeTM.frame x ++ encodeTuple xs)).2 = _
    rw [CSM.peel_frame,ih]

def parse (cap : Limits) (w : W) : Option Choice := do
  let [n,d,bits,state] := fields 4 w | none
  let c := Choice.mk n.length d.length bits state
  if c.word=w ∧ c.n≤cap.roster ∧ c.d≤cap.dimension ∧ bits.length=c.n then some c else none

theorem parse_word (cap : Limits) (c : Choice) (hn : c.n≤cap.roster) (hd : c.d≤cap.dimension)
    (hl : c.bits.length=c.n) : parse cap c.word=some c := by
  cases c with
  | mk n d bits state =>
    let xs := [List.replicate n true,List.replicate d true,bits,state]
    have h : fields 4 (encodeTuple xs)=xs := fields_tuple xs
    simp [parse,Choice.word,xs] at h ⊢
    rw [h]
    simp_all

def Choice.coalition (c : Choice) := Finset.univ.filter (fun i : Fin c.n => c.bits[i.val]?.getD false)

noncomputable def start (A : Adversary) (cap : Limits) (input : W) := (A.select.run input).map (parse cap)

variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
def view {N : ℕ} (state pk : W) (J : Finset (Fin N)) (pub : Fin N → W) (secret : J → F P) :=
  encodeTuple [state,pk,encodeTuple (List.ofFn pub),encodeTuple (List.ofFn fun i : Fin N =>
    if h : i∈J then toBits (P.val.q.log2+1) (secret ⟨i,h⟩).val else [])]

noncomputable def client (A : Adversary) (c : Choice) : Client P c.coalition := fun pk pub sec =>
  A.attack.machine.runOracle A.attack.time (view P c.state pk c.coalition pub sec)

variable (mat : (n d : ℕ) → Fin n → ThresholdSpanSharing.Form (F P) (Fin d → F P))

open Classical in
noncomputable def experiment (A : Adversary) (cap : Limits) (input : W) (Q : ℕ) :=
  (start A cap input).bind fun
    | none => PMF.pure none
    | some c => if ThresholdSpanSharing.accepts (mat c.n c.d) c.coalition then PMF.pure none else
      (BLSGroupROM.uniformScalar P).bind fun a =>
      (Probability.PMF.pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind fun H =>
      ((Probability.PMF.uniformOfFintype (Fin c.d → F P)).bind fun r =>
        let sh := fun i => mat c.n c.d i (ThresholdBLSSecurity.field P a,r)
        A.attack.runWith (real P code (fun ss => encodeTuple (List.ofFn ss)) sh (ThresholdBLSSecurity.field P ∘ H) Q)
          (view P c.state (P.val.g2 a.val) c.coalition (fun i => P.val.g2 (sh i).val) (fun j => sh j)) []).map
            fun z => BLSForgery.finish P code a H z.1 z.2

open Classical in
theorem agreement (A : Adversary) (cap : Limits) (input : W) (Q : ℕ) :
    experiment P code mat A cap input Q=(start A cap input).bind fun
      | none => PMF.pure none
      | some c => if ThresholdSpanSharing.accepts (mat c.n c.d) c.coalition then PMF.pure none else
        game P code (mat c.n c.d) (fun ss => encodeTuple (List.ofFn ss)) c.coalition (client P A c) Q := by
  rfl

end Foundations.ThresholdBLSSource
