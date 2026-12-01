import Definitions.Def_Foundations_BLSAggregateOutput

/-! # Adaptive aggregate signing and hash simulation on public challenge points -/
namespace Foundations.BLSAggregateSimulation
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSSimulation BLSAggregateROM
open BLSAggregateAccepted BLSAggregateProgramming
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)

noncomputable def route (Q : ℕ) (sign : I → Word) (other : ℕ → Word → Word)
    {k : ℕ} (q : Fin k × Word) (s : List I) : PMF (Word × List I) := PMF.pure <|
  if q.1.val = 0 then
    match decodeBy code q.2 with
    | some i => if s.length<Q then (sign i,i::s) else ([],s)
    | none => ([],s)
  else (other q.1.val q.2,s)

theorem agree_clean (Q : ℕ) (sign₀ sign₁ : I → Word) (other : ℕ → Word → Word) (marks : I → Bool)
    (agree : ∀ i, marks i=false → sign₀ i=sign₁ i) {k : ℕ} (A : Machine k) (input w : Word)
    (s : List I) (clean : ¬contaminated marks s) :
    A.runWith (route code Q sign₀ other) input [] (w,s) =
      A.runWith (route code Q sign₁ other) input [] (w,s) := by
  have keep (sign : I → Word) (q : Fin k × Word) (l : List I) (hl : contaminated marks l)
      (z : Word × List I) (hz : z∈(route code Q sign other q l).support) : contaminated marks z.2 := by
    simp only [route,PMF.mem_support_pure_iff] at hz
    subst z
    obtain ⟨j,hj,hm⟩ := hl
    refine ⟨j,?_,hm⟩
    split
    · split
      · split
        · exact List.mem_cons_of_mem _ hj
        · exact hj
      · exact hj
    · exact hj
  have h : OracleComp.IdenticalUntilBad (route code Q sign₀ other (k:=k)) (route code Q sign₁ other)
      (contaminated marks) := by
    refine ⟨?_,keep sign₀,keep sign₁⟩
    intro q l _ a t ht
    simp only [route]
    split
    · split
      next i _ =>
        split
        · cases hi : marks i
          · rw [agree _ hi]
          · have ne : t ≠ i::l := by rintro rfl; exact ht ⟨i,List.mem_cons_self,hi⟩
            simp [PMF.pure_apply,ne]
        · rfl
      · rfl
    · rfl
  exact h.probOracleComp.run_apply (A.machine.runOracle A.time input) [] w s clean

noncomputable def hashAnswer (pop : Bool) (pk : Key P) (v : BasePoint) (marks : I → Bool)
    (H : Hash (I:=I) P) (w : Word) : Option Word := do
  if pop then
    let i ← decodeBy code w
    return hashWord P v (marks i) (H (none,i))
  else
    let [u,m] ← decodeArgs 2 w | none
    let k ← readKey P u
    let i ← decodeBy code m
    return hashWord P v (decide (k=pk) && marks i) (H (some k,i))

noncomputable def simulate (pop : Bool) (Q : ℕ) (pk : Key P) (u v : BasePoint) (marks : I → Bool)
    (H : Hash (I:=I) P) (J : PopHash P) :=
  route code Q (fun i => if marks i then [] else P.val.curve.encPoint
    (P.val.curve.smul (digest P pop H pk i).val u))
    (fun port w => if port=1 then (hashAnswer P code pop pk v marks H w).getD []
      else ((readKey P w).map fun k => hashWord P v (decide (k≠pk)) (J k)).getD []) (k:=if pop then 3 else 2)

def install (pop : Bool) (pk : Key P) (u : BasePoint) (J : PopHash P) :=
  if pop then encodeTuple [pk.val,P.val.curve.encPoint (P.val.curve.smul (J pk).val u)] else pk.val

theorem mul_word (a r : Scalar P) : P.val.curve.encPoint (P.val.curve.smul r.val (point P a.val)) =
    P.val.g1 (a.val*r.val%P.val.q) := by
  rw [scalar_point]
  apply (CurveOrder.encoded_eq P.val.curve (BLSArithmetic.valid P) _ _).mpr
  simp [Params.q,Nat.mul_comm]

theorem installed (pop : Bool) (a b : Scalar P) (J : PopHash P) :
    install P pop (key P a) (point P a.val) J = publicKey P pop (popTable P a b J) a := by
  cases pop <;> simp [install,publicKey,popTable,possessionMarks,shifted,exponent,mul_word]

theorem hashes (pop : Bool) (a b : Scalar P) (marks : I → Bool) (H : Hash (I:=I) P) (w : Word) :
    hashAnswer P code pop (key P a) (point P b.val) marks H w =
      hashPort P code pop (table P pop a b marks H) w := by
  cases pop <;> simp only [hashAnswer,hashPort,Bool.false_eq_true,ite_false,ite_true,table,shifted,
    messageMarks,Bool.false_or,Bool.true_or,Bool.true_and,hashWord_eq]
  · cases h : decodeArgs 2 w with
    | none => rfl
    | some args =>
      rcases args with _|⟨u,_|⟨m,_|⟨z,zs⟩⟩⟩ <;> simp

theorem clean (pop : Bool) (Q : ℕ) (a b : Scalar P) (marks : I → Bool)
    (H : Hash (I:=I) P) (J : PopHash P) (A : Machine (if pop then 3 else 2))
    (input w : Word) (s : List I) (hs : ¬ contaminated marks s) :
    A.runWith (handler P code pop Q (table P pop a b marks H) (popTable P a b J) a) input [] (w,s) =
      A.runWith (simulate P code pop Q (key P a) (point P a.val) (point P b.val) marks H J) input [] (w,s) := by
  let pk := key P a
  let H' := table P pop a b marks H
  let J' := popTable P a b J
  let sign := fun i => P.val.g1 (a.val*(digest P pop H' pk i).val%P.val.q)
  let other := fun (port : ℕ) w => if port=1 then (hashPort P code pop H' w).getD []
    else ((readKey P w).map fun k => P.val.g1 (J' k).val).getD []
  have hr : handler P code pop Q H' J' a = route code Q sign other := by
    funext q s
    by_cases h : q.1.val=0 <;> by_cases hh : q.1.val=1 <;> cases hi : decodeBy code q.2 <;> simp [handler,route,h,hh,hi,sign,other,pk]
  rw [hr]
  unfold simulate
  simp_rw [hashes,hashWord_eq]
  apply agree_clean code Q sign _ other marks _ A input w s hs
  intro i hi
  simp [sign,H',pk,table,digest,shifted,messageMarks,hi,exponent,mul_word]

end Foundations.BLSAggregateSimulation
