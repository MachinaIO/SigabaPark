import Definitions.Def_Foundations_SaltedSigningRelay

/-! # Applying the closed forgery extractor at the final oracle channel

The channel places the submitted candidate on a closed machine's input
and returns its bounded output, independently of the external signing host. -/
namespace Foundations.SaltedPostChannel
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open HashSignS EtMM EtMR ElGamalM SchnorrIDR MRoutine
open SaltedSignatureTape (W)

def into : Prog 42 := .prim (.copy 40 39) ⨾ keepP [40]
def fromOut : Prog 42 := .prim (.copy 1 41) ⨾ keepP [1]
def arg (q : W) : Store 42 := Function.update (fun _ => []) 40 q

theorem prepared (T : ℕ) (q : W) (hq : q.length≤T) : (into.run (v0 T q [])) = arg q := by
  simp only [into,run_seq,run_prim]
  apply keep_eq
  · intro i hi; simp at hi;subst i;simp [arg,Prim.apply,List.take_of_length_le (by omega : q.length≤T+1)]
  · intro i hi;simp [arg,Function.update_apply] at *;grind

theorem returned (q w : W) : fromOut.run (Function.update (arg q) 41 w) = lv w [] := by
  simp only [fromOut,run_seq,run_prim]
  apply keep_eq
  · intro i hi;simp at hi;subst i;simp [Prim.apply,lv]
  · intro i hi;simp [lv] at *;grind

noncomputable def port (M : Machine) (T : ℕ) :=
  gR M M le_rfl T 0 into fromOut (.nop 2) (T+M.time+1) 0

theorem law {τ : Type} (O : Fin 1 × W → StateT τ PMF W) (M : Machine) (T : ℕ) (q : W) (hq : q.length≤T) :
    Relay.FwdRuns O (port M T) (Inline.layout q [] [])
      (fun u => (M.run q).map fun w => (Inline.layout q w [],u)) := by
  have hyp : GHyp M T 0 (T+M.time+1) 0 into fromOut (.nop 2) (SaltedForwardMachine.Stable T) := by
    refine ⟨⟨trivial,lf_keepP _⟩,?_,⟨trivial,lf_keepP _⟩,?_,trivial,rfl,by omega,?_,?_,?_⟩
    · simpa [into,CoinFree,coinFreeB] using cf_keepP [40]
    · simpa [fromOut,CoinFree,coinFreeB] using cf_keepP [1]
    · rintro _ _ ⟨_,rfl⟩;simp
    · rintro x _ ⟨hx,rfl⟩;rw [v1,prepared T x hx]
      refine ⟨fun i => ?_,rfl⟩
      by_cases he : i=40
      · subst i;change x.length≤T+M.time+1;omega
      · simp [arg,ℓB,he]
    · rintro x _ ⟨hx,rfl⟩ w hw;rw [v1,prepared T x hx] at hw
      change w ∈ (M.run x).support at hw
      rw [v3,v1,prepared T x hx,returned]
      exact ⟨fits_lv (by have hh := MLoop.length_le_time_of_mem_run _ _ _ hw;exact hh.trans (by omega : M.time≤T+M.time+1)) (by simp),rfl,rfl,fun h => (h rfl).elim⟩
  rw [layout_G]
  convert fwdRuns_gR (Mc:=M) (h:=le_rfl) O hyp q [] ⟨hq,rfl⟩ using 1 <;> try rfl
  funext u
  simp only [gLaw,v3,v1,prepared T q hq,returned]
  change (M.run q).map _ = (M.run q).bind _
  rw [← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w _;simp [Function.comp_def,layout_G,lv]

end Foundations.SaltedPostChannel
