import Definitions.Def_Foundations_CurveCheck

/-! # Theorem 10.2 for certified elliptic-curve groups
The same bounded machine handles every input in the public prime-order subgroup.
Its only outputs are failure and the canonical discrete logarithm. Its success
differs from the adversary's uniform-input average by at most q / 2^T.
-/
namespace Foundations.CurveSolver
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot CurveAffine CurvePoint CurveAnswer CurveShift CurveCheck

abbrev group (P : EC) : DLog.GroupDesc := ⟨P.q,P.elt⟩

def room (P : EC) (T : ℕ) := 8*(size P+T+1)
noncomputable def askM (P : EC) (T : ℕ) (A : Machine) :=
  first (room P T) (ShamirRoot.seq ⟨A,A.cost,le_rfl⟩ (clean P.q))
noncomputable def solve (P : EC) (T : ℕ) (A : Machine) :=
  ShamirRoot.seq (draw P T) (ShamirRoot.seq (askM P T A) (post P T))
noncomputable def factor (P : EC) (T : ℕ) :=
  500000*(draw P T).bound*(500000*(Carry.onFirstFactor (room P T)*(500000*(clean P.q).bound))*(post P T).bound)
theorem cost (P : EC) (T : ℕ) (A : Machine) : (solve P T A).M.cost ≤ factor P T*A.cost := by
  have ar (d c f r a : ℕ) : 500000*d*(500000*(r*(500000*a*c))*f) =
      (500000*d*(500000*(r*(500000*c))*f))*a := by ring
  exact (solve P T A).cost.trans (le_of_eq (ar (draw P T).bound (clean P.q).bound (post P T).bound
    (Carry.onFirstFactor (room P T)) A.cost))

theorem ask_law (P : EC) (T : ℕ) (A : Machine) (b : ℕ) (s : List Bool) (hs : s.length=T) :
    (askM P T A).M.run (encodeTuple [P.elt b,P.elt b,s]) =
      (A.run (P.elt b)).map (fun z => encodeTuple (input P (value P.q z) b s)) := by
  rw [askM,first,SchnorrM.SchnorrImpl.frame_append (P.elt b) [P.elt b,s],Carry.run_onFirst _ _ _ _ (by
    simp [room,encodeTuple_cons,encodeTuple_nil,elt_len,hs];omega),ShamirRoot.seq,Machine.run_andThenLin]
  change PMF.map _ ((A.run _).bind ((clean P.q).M.run))=_
  rw [PMF.map_bind,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z _
  rw [normalize,PMF.pure_map]
  simp only [input,Function.comp_apply,SchnorrM.SchnorrImpl.frame_append]

def scalarWord (P : EC) (a : ℕ) := toBits (CurveAnswer.width P.q) (a%P.q)
def result (P : EC) (a : ℕ) (s z : List Bool) :=
  if z=scalarWord P (a+val s) then scalarWord P a else []
private theorem pipeline (D Q F : Stage) (T : ℕ) (x : List Bool)
    (d : List Bool → List Bool) (oracle : List Bool → PMF (List Bool))
    (packet answer : List Bool → List Bool → List Bool)
    (hd : D.M.run x=(uniformWord T).map d)
    (hq : ∀ s,s.length=T → Q.M.run (d s)=(oracle s).map (packet s))
    (hf : ∀ s,s.length=T → ∀ z,F.M.run (packet s z)=PMF.pure (answer s z)) :
    (ShamirRoot.seq D (ShamirRoot.seq Q F)).M.run x =
      (uniformWord T).bind (fun s => (oracle s).map (answer s)) := by
  rw [ShamirRoot.seq,Machine.run_andThenLin,hd,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro s hs
  have l := BitString.length_of_mem_support_uniformList hs
  change (ShamirRoot.seq Q F).M.run (d s)=_
  rw [ShamirRoot.seq,Machine.run_andThenLin,hq s l,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  exact fun z _ => hf s l z

theorem law (P : EC) (h : P.Valid) [NeZero P.q] (T : ℕ) (A : Machine) (a : ℕ) :
    (solve P T A).M.run (P.elt a)=
      (uniformWord T).bind (fun s => (A.run (P.elt (a+val s))).map (result P a s)) := by
  apply pipeline (draw P T) (askM P T A) (post P T) T (P.elt a)
    (fun s => encodeTuple [P.elt (a+val s),P.elt (a+val s),s]) (fun s => A.run (P.elt (a+val s)))
    (fun s z => encodeTuple (input P (value P.q z) (a+val s) s)) _ (draw_law P h T a).2
    (fun s hs => ask_law P T A _ s hs)
  intro s hs z
  have ok := matching P.q z ((a+val s)%P.q) (Nat.mod_lt _ (NeZero.pos _))
  exact (post_run P h T a (value P.q z) s hs (val_bound P.q z)).trans
    (congrArg PMF.pure (if_congr ok rfl rfl))

theorem scalar_repr (P : EC) [NeZero P.q] (a : ZMod P.q) :
    LogShift.word (group P) a=scalarWord P a.val := by
  simp [LogShift.word,DLog.GroupDesc.encScalar,scalarWord,CurveAnswer.width,group,
    DHM.bitsLE_eq_toBits,Nat.mod_eq_of_lt a.val_lt]
def serialize (P : EC) [NeZero P.q] : Option (ZMod P.q) → List Bool
  | none => []
  | some b => scalarWord P b.val
theorem inj (P : EC) (h : P.Valid) [NeZero P.q] : Function.Injective (LogShift.elt (group P)) := by
  intro a b eq
  exact ZMod.val_injective _ (by simpa [Nat.mod_eq_of_lt a.val_lt,Nat.mod_eq_of_lt b.val_lt] using
    (CurveOrder.encoded_eq P h a.val b.val).mp eq)
theorem implements (P : EC) (h : P.Valid) [NeZero P.q] (T : ℕ) (A : Machine) (a : ZMod P.q) :
    (solve P T A).M.run (P.elt a.val) = (LogShift.run (group P) A a (LogShift.shifts T P.q)).map (serialize P) := by
  rw [law P h,LogShift.run,←LogFieldSolver.sampled,PMF.bind_map,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro s _
  let b : ZMod P.q := a+(val s : ZMod P.q)
  have bv : b.val=(a.val+val s)%P.q := by simp [b,ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]
  have eq : P.elt b.val=P.elt (a.val+val s) := (CurveOrder.encoded_eq P h ..).mpr (by rw [bv,Nat.mod_mod])
  have ew : LogShift.word (group P) b=scalarWord P (a.val+val s) := by rw [scalar_repr];simp [scalarWord,bv]
  change (A.run _).map _ = (((A.run (P.elt b.val)).map (LogShift.check (group P) (val s : ZMod P.q)
    (LogShift.elt (group P) b))).map (serialize P))
  rw [eq,PMF.map_comp]
  apply congrArg (fun f => (A.run (P.elt (a.val+val s))).map f)
  funext z
  change result P a.val s z = serialize P (LogShift.check (group P) (val s : ZMod P.q) (LogShift.elt (group P) b) z)
  rw [LogShift.checked (group P) (inj P h) a,ew]
  unfold result;split <;> rfl

theorem performance (P : EC) (h : P.Valid) [NeZero P.q] (T : ℕ) (A : Machine) (a : ZMod P.q) :
    (solve P T A).M.cost≤factor P T*A.cost ∧
    (∀ z∈((solve P T A).M.run (P.elt a.val)).support,z=[] ∨ z=scalarWord P a.val) ∧
    |prob ((solve P T A).M.run (P.elt a.val)) (·=scalarWord P a.val) -
      prob (LogShift.reference (group P) A) (·=true)| ≤ (P.q:ℝ)/2^T := by
  refine ⟨cost ..,?_,?_⟩
  · intro z hz
    rw [implements P h] at hz
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    rcases LogShift.verified (group P) (inj P h) A a _ v hv with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have e := LogShift.dyadic T (group P) (inj P h) A a
    rw [implements P h]
    have pred : ∀ v : Option (ZMod P.q),serialize P v=scalarWord P a.val ↔ v=some a := by
      intro v
      cases v with
      | none =>
        have hz : (scalarWord P a.val).length≠0 := by simp [scalarWord,CurveAnswer.width]
        simp [serialize,show []≠scalarWord P a.val by intro hh;exact hz (by rw [←hh];rfl)]
      | some b =>
        simp only [serialize,Option.some.injEq]
        constructor
        · intro hh
          have hv := congrArg val hh
          rw [←scalar_repr P b,←scalar_repr P a,LogShift.read_word (group P) b,LogShift.read_word (group P) a] at hv
          exact ZMod.val_injective _ hv
        · rintro rfl;rfl
    have pr (μ : PMF (Option (ZMod P.q))) : prob (μ.map (serialize P)) (·=scalarWord P a.val) =
        prob (μ.map fun v => decide (v=some a)) (·=true) := by
      simp only [prob,PMF.toOuterMeasure_map_apply]
      congr 2;ext v;simp [pred]
    rw [pr];exact e
end Foundations.CurveSolver
