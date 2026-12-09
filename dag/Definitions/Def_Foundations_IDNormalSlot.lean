import Definitions.Def_Foundations_IDNamedFork
import Definitions.Def_Foundations_IDPublicEmbedding
import Definitions.Def_Foundations_IDDirectOracle
/-! # Normalizing a repeated-verifier slot
A slot asks the public challenge oracle once on its first commitment. All
subsequent opens and finishes have deterministic replies. The accepting
response and its original commitment remain available for nomination. -/
namespace Foundations.IDNormalSlot
open SigabaNeo Cslib IDDirectBridge SchnorrID
open IDNamedFork (C)
inductive Slot (h : ℕ)
  | unused
  | pending (t : W) (c : C h)
  | closed (t : W) (c : C h) (z : Option W)
def view {h : ℕ} (keep : W → W) (active : Bool) : Slot h → ID.GameState
  | .unused => {impersonating:=active}
  | .pending t c => (after keep t c true none).1
  | .closed t c z => (after keep t c false z).1
def openReply {h : ℕ} (t : W) (c : C h) : W × Slot h :=
  (encodeTuple [[],List.ofFn c],.pending t c)
open Classical in
noncomputable def finish {h : ℕ} (good : W → W → W → Prop) (s : Slot h) (w : W) : W × Slot h :=
  match s with
  | .pending t c =>
    match finZ w with
    | some z => let hit := decide (good t (List.ofFn c) z)
                (encBit hit,.closed t c (if hit then some z else none))
    | none => ([],s)
  | _ => ([],s)
noncomputable def call {h : ℕ} (good : W → W → W → Prop) (isOpen : Bool) (w : W) (s : Slot h) :
    PMF (W × Slot h) :=
  if isOpen then
    match s with
    | .unused => (Probability.PMF.uniformOfFintype (C h)).map (openReply w)
    | _ => PMF.pure ([],s)
  else PMF.pure (finish good s w)
private theorem forget (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (q : Q3) (s : RState) :
    (orec p I vk sk q s).map (fun a => (a.1,a.2.1))=odir p I vk sk q s.1 := by
  rw [orec,PMF.map_comp];exact PMF.map_id _
private theorem closed_eq {h : ℕ} (keep : W → W) (good : W → W → W → Prop)
    (w t : W) (c : C h) (pending : Bool) (win : Option W) (ok : pending=true → win=none)
    (isOpen : Bool) :
    let s : Slot h := if pending then .pending t c else .closed t c win
    let ans := answer keep good t c pending win (if isOpen then (1,w) else (2,w))
    (call good isOpen w s).map (fun a => (a.1,view keep true a.2))=PMF.pure (ans.1,ans.2.1) := by
  classical
  cases pending <;> cases isOpen <;> simp [call,view,finish,answer,ok,after]
  all_goals cases e : finZ w <;> simp [view,after]
  all_goals split <;> simp_all [view,after]
theorem simulation {h : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W)
    (good : W → W → W → Prop) (laws : IDDirectBridge.Laws p I h vk keep good)
    (s : Slot h) (isOpen : Bool) (w : W) :
    IDRepeatedHost.single p I vk sk (if isOpen then 4 else 5) w (view keep true s)=
      (call good isOpen w s).map (fun a => (a.1,view keep true a.2)) := by
  have conv (a : ID.GameState) : IDRepeatedHost.single p I vk sk (if isOpen then 4 else 5) w a=
      odir p I vk sk (if isOpen then (1,w) else (2,w)) a := by cases isOpen <;> rfl
  rw [conv]
  cases s with
  | unused =>
    cases isOpen
    · simp only [Bool.false_eq_true,ite_false]
      rw [odir_two]
      simp only [view,call,finish,PMF.pure_map]
      split <;> try rfl
      split <;> simp [List.getD,view,call,finish]
      all_goals simp only [Bool.false_eq_true,ite_false,PMF.pure_map]
    · simp only [ite_true]
      rw [odir_one,if_pos (by rfl),laws.verify1,uniformWord_eq,PMF.map_comp,PMF.map_comp]
      simp [call,openReply,PMF.map_comp,Function.comp_def,view,after]
      rfl
  | pending t c =>
    simp only [view]
    rw [←forget _ _ _ _ _ (after keep t c true none),post keep good laws sk t c true none (by simp),PMF.pure_map]
    exact (closed_eq keep good w t c true none (by simp) isOpen).symm
  | closed t c z =>
    simp only [view]
    rw [←forget _ _ _ _ _ (after keep t c false z),post keep good laws sk t c false z (by simp),PMF.pure_map]
    exact (closed_eq keep good w t c false z (by simp) isOpen).symm
end Foundations.IDNormalSlot
