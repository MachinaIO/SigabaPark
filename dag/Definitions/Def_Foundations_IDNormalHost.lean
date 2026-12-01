import Definitions.Def_Foundations_IDNormalSlot
/-! # Full four-channel repeated-verifier normalization
The first phase supplies honest transcripts. Once impersonation begins, every
fresh slot requests one uniform challenge; all decisions and duplicate requests
are deterministic. The attacker retains its native clock and all four channels. -/
namespace Foundations.IDNormalHost
open SigabaNeo Cslib IDNormalSlot IDNamedFork
abbrev S (r h : ℕ) := Bool × (Fin r → Slot h)
def project {r h : ℕ} (keep : W → W) (s : S r h) : IDRepeatedHost.State r :=
  (s.1,fun j => view keep s.1 (s.2 j))
def empty (r h : ℕ) : S r h := (false,fun _ => .unused)
noncomputable def handler {r h : ℕ} (transcripts : PMF W) (good : W → W → W → Prop)
    (q : Fin 4 × W) (s : S r h) : PMF (W × S r h) :=
  if q.1=0 then
    if s.1 then PMF.pure ([],s) else transcripts.map fun t => (t,s)
  else if q.1=1 then PMF.pure ([],(true,s.2))
  else if s.1 then
    match IDRepeatedHost.readSlot (r:=r) q.2 with
    | none => PMF.pure ([],s)
    | some (i,w) => (call good (decide (q.1=2)) w (s.2 i)).map fun a => (a.1,true,Function.update s.2 i a.2)
  else PMF.pure ([],s)
private theorem start {h : ℕ} (keep : W → W) (b : Bool) (s : Slot h) :
    IDRepeatedHost.beginSlot (view keep b s)=view keep true s := by cases s <;> rfl
private theorem upd {r h : ℕ} (keep : W → W) (ss : Fin r → Slot h) (i : Fin r) (x : Slot h) :
    Function.update (fun j => view keep true (ss j)) i (view keep true x)=
      fun j => view keep true (Function.update ss i x j) := by
  funext j;by_cases e : j=i <;> simp [e,Function.update_apply]
theorem step {r h : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W)
    (good : W → W → W → Prop) (laws : IDDirectBridge.Laws p I h vk keep good) (q : Fin 4 × W) (s : S r h) :
    IDRepeatedHost.host p I vk sk q (project keep s)=
      (handler (IDTranscript.transcript p I vk sk) good q s).map fun a => (a.1,project keep a.2) := by
  obtain ⟨b,ss⟩ := s
  unfold handler IDRepeatedHost.host
  dsimp only [project]
  by_cases a : q.1=0
  · cases b <;> simp [a,PMF.map_comp,Function.comp_def,project]
  · by_cases v : q.1=1
    · simp [a,v,project,start]
    · simp only [a,v,if_false]
      cases b
      · simp [project]
      · simp only [ite_true,Bool.true_eq]
        cases e : IDRepeatedHost.readSlot (r:=r) q.2 with
        | none => simp [project]
        | some p' =>
          obtain ⟨i,w⟩ := p'
          have eq := simulation p I vk sk keep good laws (ss i) (decide (q.1=2)) w
          simp only [decide_eq_true_eq] at eq
          dsimp only
          rw [eq]
          simp [PMF.map_comp,Function.comp_def,project,upd]
theorem normalization {r h : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W)
    (good : W → W → W → Prop) (laws : IDDirectBridge.Laws p I h vk keep good) (A : Machine 4) (input : W) :
    A.runWith (IDRepeatedHost.host p I vk sk) input (IDRepeatedHost.initial r)=
      (A.runWith (handler (IDTranscript.transcript p I vk sk) good) input (empty r h)).map
        (fun a => (a.1,project keep a.2)) :=
  SchnorrID.runWith_stateMap_inv _ _ (project keep) (fun _ => True)
    (fun q s _ => step p I vk sk keep good laws q s) (fun _ _ _ _ _ => trivial)
    (A.machine.runOracle A.time input) (empty r h) trivial
end Foundations.IDNormalHost
