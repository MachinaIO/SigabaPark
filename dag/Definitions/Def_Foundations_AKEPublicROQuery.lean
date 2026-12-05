import Definitions.Def_Foundations_AKEMemoizedKeys
import Definitions.Def_Foundations_AKEPublicClassifier

/-! # Recovering the Chapter 21 DH term from a public random-oracle query
A uniform index selects a word from the public ROM journal. The extraction
uses the mixed and ephemeral components of that word and the known scalar
and public group elements. The loss applies to any joint terminal trace law,
including adaptively chosen public queries and repeated words.
-/
namespace Foundations.AKEPublicROQuery
open SigabaNeo Cslib Cslib.Probability.PMF AKEPartner AKEROMInputs
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

def wire (enc : G → W) (x : Core G) (ids : List W) := encodeTuple
  ([enc x.mixed,enc x.ephemeral,enc x.leftStatic,enc x.leftEphemeral,enc x.rightStatic,enc x.rightEphemeral]++ids)

def solve (read : W → Option G) (a : ZMod q) (b y correction : G) (raw : W) : Option G := do
  match AKEPublicClassifier.scan [] raw with
  | m::d::_ => return crossTerm a (←read m) (←read d) b y-correction
  | _ => none

theorem unblinded (e : ZMod q ≃ₗ[ZMod q] G) (enc : G → W) (read : W → Option G)
    (codec : ∀ u, read (enc u)=some u) (a x b y : ZMod q) (p t : W) :
    solve read a (e b) (e y) 0 (wire enc (left e a x (e b) (e y)) [p,t])=some (e (x*b)) := by
  have linear (k l : ZMod q) : k • e l=e (k*l) := by rw [←e.map_smul];rfl
  simp only [solve,wire,AKEPublicClassifier.parse,left,List.cons_append,List.nil_append,codec,
    ←e.map_add,linear]
  change some (crossTerm a (e ((a+x)*(b+y))) (e (x*y)) (e b) (e y)-0)=_
  rw [sub_zero,cdh_identity]

theorem blinded (e : ZMod q ≃ₗ[ZMod q] G) (enc : G → W) (read : W → Option G)
    (codec : ∀ u, read (enc u)=some u) (a s x b t y : ZMod q) :
    solve read (a+s) (e (b+t)) (e y) (t • e x)
      (wire enc (left e (a+s) x (e (b+t)) (e y)) [])=some (e (x*b)) := by
  have linear (k l : ZMod q) : k • e l=e (k*l) := by rw [←e.map_smul];rfl
  simp only [solve,wire,AKEPublicClassifier.parse,left,List.cons_append,List.nil_append,codec,
    ←e.map_add,linear]
  exact congrArg some (by simpa only [linear] using blinded_identity e a s x b t y)

noncomputable def event {α : Type} (P : α → Prop) (x : α) : Bool := by classical exact decide (P x)

/-- The guess is independent of the entire experiment. The postprocessor
receives only its indexed public query and whatever public challenge data
was already used to define the solver. The target is used only in scoring. -/
theorem loss {α β : Type} (Q : ℕ) (D : PMF α) (journal : α → ROM.State)
    (key : α → W) (recover : W → Option β) (target : α → β)
    (solves : ∀ z, recover (key z)=some (target z)) :
    (D.map (event (fun z => key z∈((journal z).publicLog.take (Q+1))))) true ≤
      ((Q+1 : ℕ) : ENNReal)*(((uniformOfFintype (Fin (Q+1))).bind fun j =>
        D.map (event (fun z => ((journal z).publicLog[j.val]?).bind recover=some (target z)))) true) := by
  classical
  let U := uniformOfFintype (Fin (Q+1))
  let hit := fun z => key z∈((journal z).publicLog.take (Q+1))
  let win := fun (j : Fin (Q+1)) z => ((journal z).publicLog[j.val]?).bind recover=some (target z)
  have one (z : α) : PMF.pure (event hit z) true ≤
      ((Q+1 : ℕ) : ENNReal)*((U.map (fun j => event (win j) z)) true) := by
    by_cases h : hit z
    · let l := (journal z).publicLog.take (Q+1)
      have mem : key z∈l := h
      have ix := List.idxOf_lt_length_of_mem mem
      let j : Fin (Q+1) := ⟨l.idxOf (key z),ix.trans_le (List.length_take_le ..)⟩
      have hj : l[j.val]?=some (key z) := List.getElem?_idxOf mem
      have grab : (journal z).publicLog[j.val]?=some (key z) := by
        simpa [l,List.getElem?_take,j.isLt] using hj
      have ok : event (win j) z=true := by simp [event,win,grab,solves]
      have ub : U j ≤ (U.map (fun i => event (win i) z)) true := by
        rw [PMF.map_apply];apply le_trans _ (ENNReal.le_tsum j);simp [ok]
      have nz : ((Q+1 : ℕ) : ENNReal)≠0 := by positivity
      have inv := ENNReal.mul_inv_cancel nz (ENNReal.natCast_ne_top _)
      simp only [Nat.cast_add,Nat.cast_one] at inv
      simpa [event,h,U,uniformOfFintype_apply,inv] using
        mul_le_mul_of_nonneg_left ub (zero_le (a:=((Q+1 : ℕ) : ENNReal)))
    · simp [event,h]
  have comm : (U.bind fun j => D.map (event (win j)))=D.bind (fun z => U.map (fun j => event (win j) z)) := by
    simp only [←PMF.bind_pure_comp,Function.comp_def];apply PMF.bind_comm
  change _≤((Q+1 : ℕ):ENNReal)*((U.bind _) true)
  rw [comm,PMF.bind_apply,←ENNReal.tsum_mul_left,←PMF.bind_pure_comp,PMF.bind_apply]
  apply tsum_le_tsum
  intro z
  simpa [hit,Function.comp_def,mul_left_comm] using mul_le_mul_of_nonneg_left (one z) (zero_le (a:=D z))

end Foundations.AKEPublicROQuery
