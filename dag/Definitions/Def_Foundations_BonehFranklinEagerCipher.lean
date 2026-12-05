import Definitions.Def_Foundations_BonehFranklinUniformEndpoint
import Mathlib.Data.Set.Finite.List

/-! A finite eager group-valued oracle for the cipher endpoint. Table
completion is a proof coupling; the native challenger maintains its
original lazy table. The adversary output and challenge state are retained. -/
namespace Foundations.BonehFranklin.EagerCipher
open SigabaNeo Cslib ROM IndexedSimulator
abbrev Id (p : IBE.Params) := {i : Word // IBE.IsId p i}
noncomputable instance ids (p : IBE.Params) : Fintype (Id p) := by
  classical
  have h : {i : Word | IBE.IsId p i}.Finite :=
    (List.finite_length_le Bool (p.idLens.sup id)).subset (fun w hw => Finset.le_sup (f:=id) hw)
  exact h.fintype

abbrev Table (P : CP) (p : IBE.Params) := Id p → Fin P.val.q
def lookup (P : CP) (p : IBE.Params) (s : ReservedIndex.Plain P) (i : Id p) := s.lookup i.val
noncomputable def complete (P : CP) (p : IBE.Params) (s : IndexPrivacy.Log (ReservedIndex.Plain P)) :=
  RandomOracle.complete (fun _ : Id p => BLSGroupROM.uniformScalar P) (lookup P p s.1)
def value (P : CP) (p : IBE.Params) (tab : Table P p) (w : Word) :=
  if h : IBE.IsId p w then P.val.g1 (tab ⟨w,h⟩).val else []
noncomputable def query (P : CP) (p : IBE.Params) (_ : Bool) (w : Word) (tab : Table P p) :=
  PMF.pure (value P p tab w,tab)

theorem hash (P : CP) (p : IBE.Params) (pub : Bool) (w : Word) (s : IndexPrivacy.Log (ReservedIndex.Plain P)) :
    (IndexPrivacy.hash P p (ReservedIndex.plain P) pub w s).bind
        (fun z => (complete P p z.2).map (z.1,·)) =
      (complete P p s).bind (query P p pub w) := by
  classical
  rw [show query P p pub w=(fun tab => PMF.pure (value P p tab w,tab)) from rfl]
  by_cases legal : IBE.IsId p w
  · let i : Id p := ⟨w,legal⟩
    let U := fun _ : Id p => BLSGroupROM.uniformScalar P
    have upd (r : Fin P.val.q) : lookup P p ((w,r)::s.1)=Function.update (lookup P p s.1) i (some r) := by
      funext j
      by_cases eq : j=i
      · subst j;simp [lookup,i]
      · have ne : j.val≠w := fun h => eq (Subtype.ext h)
        simp [lookup,Function.update_of_ne eq,List.lookup,show (j.val==w)=false from beq_eq_false_iff_ne.mpr ne]
    have e := congrArg (PMF.map (fun z : Fin P.val.q × Table P p => (P.val.g1 z.1.val,z.2)))
      (RandomOracle.answer_complete U (lookup P p s.1) i)
    cases found : s.1.lookup w with
    | none =>
      have miss : lookup P p s.1 i=none := found
      simpa only [IndexPrivacy.hash,legal,ite_true,ReservedIndex.plain,memoize,found,Probability.PMF.monad_bind_eq_bind,
        Probability.PMF.monad_pure_eq_pure,PMF.bind_bind,PMF.bind_map,PMF.map_bind,PMF.map_comp,
        PMF.pure_bind,PMF.map,Function.comp_def,complete,upd,RandomOracle.answer,miss,U,query,value,dif_pos legal,dite_true,i]
        using e
    | some r =>
      have hit : lookup P p s.1 i=some r := found
      simpa only [IndexPrivacy.hash,legal,ite_true,ReservedIndex.plain,memoize,found,Probability.PMF.monad_bind_eq_bind,
        Probability.PMF.monad_pure_eq_pure,PMF.bind_bind,PMF.bind_map,PMF.map_bind,PMF.map_comp,
        PMF.pure_bind,PMF.map,Function.comp_def,complete,RandomOracle.answer,hit,U,query,value,dif_pos legal,dite_true,i]
        using e
  · simp [IndexPrivacy.hash,legal,complete,query,value,PMF.map,Function.comp_def]

def visible {S : Type} (r : Word × IBE.GameState × S) := (r.1,r.2.1)

noncomputable def trial (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (u : Pairing.TwistPoint)
    (a : ℕ) (A : Machine 3) (input : Word) (tab : Table P p) :=
  (A.runWith (Adaptive.reply P.val p C (query P p) b u a) input ({},tab)).map visible

theorem adaptive (P : CP) (p : IBE.Params) (C : Components) (b : Bool)
    (u : Pairing.TwistPoint) (a : ℕ) (A : Machine 3) (input : Word) :
    (A.runWith (challenger P.val p C b u a) input ({},ROM.empty)).map visible =
      (Probability.PMF.pi (fun _ : Id p => BLSGroupROM.uniformScalar P)).bind (trial P p C b u a A input) := by
  let o := Adaptive.reply P.val p C (IndexPrivacy.hash P p (ReservedIndex.plain P)) b u a
  let e := Adaptive.reply P.val p C (query P p) b u a
  let R := IndexPrivacy.liftRel (complete P p)
  let st : IBE.GameState × IndexPrivacy.Log (ReservedIndex.Plain P) := ({},[],[],[])
  have sim := ProbOracleComp.runWith_simulation o e R
    (IndexPrivacy.lift_step P.val p C b u a _ _ _ (hash P p)) (A.machine.runOracle A.time input) st
  have obs := congrArg (PMF.map visible) sim
  rw [←IndexPrivacy.public_run,PMF.map_comp]
  have project : visible ∘ (Prod.map (id : Word → Word) (Prod.map (id : IBE.GameState → _) (IndexPrivacy.toROM P))) = visible := by
    funext z;rcases z with ⟨w,n,st⟩;rfl
  rw [project]
  have const {α β : Type} (D : PMF α) (v : β) : D.map (fun _ => v)=PMF.pure v := PMF.map_const ..
  have init : lookup P p []=(fun _ => none) := rfl
  rw [show trial P p C b u a A input=(fun tab => (A.runWith e input ({},tab)).map visible) from rfl]
  simp only [R,IndexPrivacy.liftRel,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,
    visible,const,PMF.bind_pure_comp,st,complete,init,List.lookup_nil,RandomOracle.complete_empty,
    o,e,Machine.runWith,trial,Prod.map_apply,id_eq] at obs ⊢
  simpa only [PMF.map,Function.comp_def,Prod.map_apply,id_eq,visible] using obs

end Foundations.BonehFranklin.EagerCipher
