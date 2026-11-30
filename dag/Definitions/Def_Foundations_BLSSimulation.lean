import Definitions.Def_Foundations_BLSForgery

/-!
# The BLS oracle simulation on a co-CDH input

The semantic simulator receives the two challenge points [α]G1 and
[β]G1; the forger receives [α]G2. It masks marked hash outputs by adding
[β]G1, answers unmarked signing requests by multiplying [α]G1 by the
known mask, and returns the empty word on a marked signing request.
At every transcript without a marked signing request the full clocked
machine has exactly its real point probability.
-/
namespace Foundations.BLSSimulation
open SigabaNeo Cslib Pairing BLSGroupROM BLSArithmetic ROM

variable {I : Type} [Fintype I] [DecidableEq I]
variable (P : Certified.Params) (code : I ↪ Word)

def shifted (b : Scalar P) (marks : I → Bool) (mask : I → Scalar P) (i : I) :=
  exponent P b (marks i,mask i)

theorem table_shift (b : Scalar P) (marks : I → Bool) :
    (Probability.PMF.pi (fun _ : I => uniformScalar P)).map (shifted P b marks) =
      Probability.PMF.pi (fun _ : I => uniformScalar P) := by
  have h (i : I) : (uniformScalar P).map (fun r => exponent P b (marks i,r)) = uniformScalar P := by
    cases hm : marks i
    · exact PMF.map_id _
    · exact Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight b)
  exact (Probability.PMF.pi_map (fun _ : I => uniformScalar P)
    (fun i r => exponent P b (marks i,r))).symm.trans (by simp_rw [h])

def hashWord (v : BasePoint) (mark : Bool) (r : Scalar P) : Word :=
  if mark then P.val.curve.encPoint (P.val.curve.add (point P r.val) v)
  else P.val.g1 r.val

theorem hashWord_eq (b r : Scalar P) (mark : Bool) :
    hashWord P (point P b.val) mark r = P.val.g1 (exponent P b (mark,r)).val := by
  cases mark
  · rfl
  · let C := P.val.curve
    have hc := valid P
    let _ : Fact C.p.Prime := ⟨hc.1⟩
    let G := CurveOrder.gen C hc
    have raw (k : ℕ) : point P k = CurveModel.raw C (k • G) := CurveOrder.scalar_gen C hc k
    change C.encPoint (C.add (point P r.val) (point P b.val)) = C.elt (r+b).val
    rw [raw r.val, raw b.val, CurveModel.raw_add C hc.2.1, ← add_nsmul, ← CurveOrder.scalar_gen C hc]
    apply (CurveOrder.encoded_eq C hc _ _).mpr
    change (r.val+b.val)%P.val.q = ((r.val+b.val)%P.val.q)%P.val.q
    rw [Nat.mod_mod]

noncomputable def reply (Q : ℕ) (hash sign : I → Word) (query : Fin 2 × Word)
    (signed : List I) : Word × List I :=
  match decodeBy code query.2 with
  | none => ([],signed)
  | some j =>
    if query.1 = 1 then (hash j,signed)
    else if signed.length < Q then (sign j,j::signed) else ([],signed)

def contaminated (marks : I → Bool) (s : List I) : Prop := ∃ j ∈ s, marks j = true

theorem clean_run (Q : ℕ) (hash sign₀ sign₁ : I → Word) (marks : I → Bool)
    (agree : ∀ i, marks i = false → sign₀ i = sign₁ i)
    (A : Machine 2) (input w : Word) (s : List I) (clean : ¬ contaminated marks s) :
    A.runWith (fun q l => PMF.pure (reply code Q hash sign₀ q l)) input [] (w,s) =
      A.runWith (fun q l => PMF.pure (reply code Q hash sign₁ q l)) input [] (w,s) := by
  let O (sign : I → Word) := fun (q : Fin 2 × Word) (l : List I) =>
    PMF.pure (reply code Q hash sign q l)
  have keep (sign : I → Word) (q : Fin 2 × Word) (l : List I) (hl : contaminated marks l)
      (out : Word × List I) (ho : out ∈ (O sign q l).support) : contaminated marks out.2 := by
    simp only [O,PMF.mem_support_pure_iff] at ho
    subst out
    obtain ⟨j,hj,hm⟩ := hl
    refine ⟨j,?_,hm⟩
    unfold reply
    split
    · exact hj
    · split
      · exact hj
      · split
        · exact List.mem_cons_of_mem _ hj
        · exact hj
  have h : OracleComp.IdenticalUntilBad (O sign₀) (O sign₁) (contaminated marks) := by
    refine ⟨?_,keep sign₀,keep sign₁⟩
    intro q l _ a t ht
    simp only [O,reply]
    split
    · rfl
    next i _ =>
      split
      · rfl
      · split
        · cases hi : marks i
          · rw [agree i hi]
          · have ne : t ≠ i::l := by rintro rfl; exact ht ⟨i,List.mem_cons_self,hi⟩
            simp [PMF.pure_apply,ne]
        · rfl
  exact h.probOracleComp.run_apply (A.machine.runOracle A.time input) [] w s clean

noncomputable def simulated (Q : ℕ) (u v : BasePoint) (marks : I → Bool) (mask : I → Scalar P)
    (q : Fin 2 × Word) (l : List I) : PMF (Word × List I) :=
  PMF.pure (reply code Q (fun i => hashWord P v (marks i) (mask i))
    (fun i => if marks i then [] else P.val.curve.encPoint (P.val.curve.smul (mask i).val u)) q l)

theorem simulate_clean (Q : ℕ) (a b : Scalar P) (marks : I → Bool) (mask : I → Scalar P)
    (A : Machine 2) (w : Word) (signed : List I) (clean : ¬ contaminated marks signed) :
    A.runWith (BLSForgery.handler P code Q a (shifted P b marks mask)) (P.val.g2 a.val) [] (w,signed) =
    A.runWith (simulated P code Q (point P a.val) (point P b.val) marks mask) (P.val.g2 a.val) [] (w,signed) := by
  let H := shifted P b marks mask
  let h := fun i => P.val.g1 (H i).val
  let s := fun i => P.val.g1 (a.val*(H i).val%P.val.q)
  let s' := fun i => if marks i then [] else P.val.curve.encPoint (P.val.curve.smul (mask i).val (point P a.val))
  have hr : BLSForgery.handler P code Q a H = fun q l => PMF.pure (reply code Q h s q l) := by
    funext q l
    cases hd : decodeBy code q.2 <;> by_cases hp : q.1 = 1 <;> by_cases hl : l.length < Q <;>
      simp [BLSForgery.handler,reply,hd,hp,hl,h,s]
  have hs : simulated P code Q (point P a.val) (point P b.val) marks mask =
      fun q l => PMF.pure (reply code Q h s' q l) := by
    funext q l
    simp only [simulated,hashWord_eq,h,H,shifted,s']
  rw [hr,hs]
  apply clean_run code Q h s s' marks _ A _ w signed clean
  intro i hi
  simp only [s,s',H,shifted,exponent,hi,Bool.false_eq_true,ite_false,scalar_point]
  apply (CurveOrder.encoded_eq P.val.curve (valid P) _ _).mpr
  simp [Nat.mul_comm,Pairing.Params.q]

end Foundations.BLSSimulation
