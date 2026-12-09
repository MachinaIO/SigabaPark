import Definitions.Def_Foundations_BLSAggregateCorrect
import Definitions.Def_Foundations_BonehBoyenAlgorithms

/-! # Pairing calls in BLS verification

On decoded subgroup inputs each listed evaluation runs the supplied encoded
pairing machine. Its clock and description size are both included in the
per-call charge. Parsing, subgroup checks, hashes and the target product
are outside this pairing-only charge. -/
namespace Foundations.BLSPairingCalls
open SigabaNeo Cslib Pairing BLSGroupROM BLSAggregateROM ROM
variable (P : Certified.Params)
abbrev Call := Scalar P × Scalar P

def argument (c : Call P) := encodeTuple [P.val.g1 c.1.val,P.val.g2 c.2.val]
def result (c : Call P) := P.val.encGT (P.val.pair (BLSArithmetic.point P c.1.val)
  (P.val.smul2 c.2.val P.val.gen2))

def one : Scalar P := ⟨1,(Params.primes_of_check P.property.1).2.one_lt⟩

noncomputable def runCalls (e : BonehBoyen.Evaluator P.val) : List (Call P) → PMF (List Word)
  | [] => PMF.pure []
  | c :: cs => (e.machine.run (argument P c)).bind fun y =>
      (runCalls e cs).map (y :: ·)

theorem runCalls_law (e : BonehBoyen.Evaluator P.val) (cs : List (Call P)) :
    runCalls P e cs = PMF.pure (cs.map (result P)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h : e.machine.run (argument P c) = PMF.pure (result P c) := e.law c.1 c.2
    simp [runCalls,h,ih,PMF.pure_bind,PMF.pure_map]

def ordinary (sig hash pk : Scalar P) : List (Call P) := [(sig,one P),(hash,pk)]

noncomputable def aggregate {I : Type} (pop : Bool) (H : Hash (I := I) P)
    (J : PopHash P) (sig : Scalar P) (entries : List (Key P × I))
    (proofs : List (Key P × Scalar P)) : List (Call P) :=
  (sig,one P) :: entries.map (fun (k,m) => (digest P pop H k m,exponentOf P k)) ++
    (if pop then proofs.flatMap (fun (k,s) => ordinary P s (J k) (exponentOf P k)) else [])

def charge (pairCost : ℕ) (cs : List (Call P)) := cs.length * pairCost

theorem ordinary_cost (e : BonehBoyen.Evaluator P.val) (sig hash pk : Scalar P) :
    charge P e.machine.cost (ordinary P sig hash pk) = 2 * BonehBoyen.pairCost e := rfl

theorem aggregate_cost {I : Type} (e : BonehBoyen.Evaluator P.val) (pop : Bool)
    (H : Hash (I := I) P) (J : PopHash P) (sig : Scalar P) (entries : List (Key P × I))
    (proofs : List (Key P × Scalar P)) :
    charge P e.machine.cost (aggregate P pop H J sig entries proofs) =
      (1 + entries.length + (if pop then 2*proofs.length else 0)) * BonehBoyen.pairCost e := by
  have h (ps : List (Key P × Scalar P)) :
      (ps.flatMap (fun (k,s) => ordinary P s (J k) (exponentOf P k))).length = 2*ps.length := by
    induction ps with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,ih,List.length_cons];
                      change 2+2*xs.length = 2*(xs.length+1); omega
  cases pop <;> simp [aggregate,charge,BonehBoyen.pairCost,h,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

end Foundations.BLSPairingCalls
