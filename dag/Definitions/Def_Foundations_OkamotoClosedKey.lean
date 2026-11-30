import Definitions.Def_Foundations_Impl_Okamoto_Commit

/-! A representation key generator for an external discrete-log challenge.
The group word for the second base arrives on the input tape. The same
machine handles every logarithm in the subgroup. -/
namespace Foundations.OkamotoClosedKey
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open DLog SchnorrM SchnorrM.SchnorrImpl DHM ElGamalM.ElG NumberKit Okamoto

def setup (P : ZpParams) (t : ℕ) : Prog 42 :=
  setupC P ⨾ .prim (.copy 17 0) ⨾ .prim (.snoc 17 false) ⨾ moveN 12 2 t ⨾ .prim (.copy 16 2) ⨾ .prim (.copy 2 12)
def prep (P : ZpParams) (t : ℕ) := 3*(t+t)+1+pcount (setup P t)
theorem shape (P : ZpParams) (t : ℕ) : Shape (t+t) (setup P t) Commit.core (Commit.post P) (prep P t) (Commit.B P) where
  lf_setup := ⟨lf_setupC _,trivial,trivial,lf_moveN ..,trivial,trivial⟩
  cf_setup := cf_seq (cf_setupC _) (cf_seq rfl (cf_seq rfl (cf_seq (coinFree_moveN ..) (cf_seq rfl rfl))))
  wf_setup := ⟨wf_setupC _,trivial,trivial,wf_moveN ..,trivial,trivial⟩
  ng_core := (Commit.shape P t []).ng_core
  wf_core := (Commit.shape P t []).wf_core
  tbC_core := (Commit.shape P t []).tbC_core
  tbD_core := (Commit.shape P t []).tbD_core
  lf_post := (Commit.shape P t []).lf_post
  cf_post := (Commit.shape P t []).cf_post
  wf_post := (Commit.shape P t []).wf_post
  pc_pre := le_rfl
  pc_post := le_rfl

noncomputable def keygen (P : ZpParams) (t : ℕ) := machB (t+t) (setup P t) Commit.core (Commit.post P) P.width

theorem setup_eq (P : ZpParams) (t : ℕ) (H u : List Bool) :
    run (setup P t) (Function.update (inputStore 0 H) 2 u)=
    run (Commit.setup P t H) (Function.update (inputStore 0 H) 2 u) := by
  let s := run (setupC P) (Function.update (inputStore 0 H) 2 u)
  have init := init_setupC P H u
  have zero : s 0=H := init.t0
  have blank : s 17=[] := init.blank 17 (by decide)
  have e : run (.prim (.snoc 17 false)) (run (.prim (.copy 17 0)) s)=run (emitW 17 (H++[false])) s := by
    simp [run_prim,Prim.apply,run_emitW,zero,blank]
  simp only [setup,Commit.setup,run_seq];rw [e]

theorem law (P : ZpParams) (t : ℕ) (hv : P.Valid) (h : ZMod P.q) :
    (keygen P t).run (P.elt h.val)=(Okamoto.drawPair P.q t).map fun ab =>
      encodeTuple [(model P hv h).vword ((model P hv h).linear 0 ab),(model P hv h).xword ab] := by
  apply Eq.trans _ (Commit.run_commit t hv h [])
  rw [keygen,Commit.machine,run_machB (shape P t),run_machB (Commit.shape ..)]
  rw [List.take_of_length_le (by simp [length_elt])]
  apply congrArg (PMF.map · (BitString.uniformList (t+t))) -- equality of coin readers
  funext u
  rw [setup_eq,Commit.output t hv h,Commit.output t hv h]

theorem uniform : ∃ C d : ℕ,∀ (P : ZpParams) (t : ℕ),P.Valid →
    (keygen P t).cost≤C*(P.width+t+1)^d := by
  refine ⟨8018*120^4+1038*3^42*71000^2,4,fun P t hv => ?_⟩
  let X := P.width+t+1
  have hs := Sw_le hv
  have ha : prep P t≤40*X := by simp [prep,setup,pcount,pcount_setupC,pcount_moveN,X];omega
  have hb : Commit.B P≤40*X := by simp [Commit.B,Commit.post,pcount,pcount_outG,Commit.pairLen,X];omega
  have small : Commit.core.size≤62000 := by
    simp only [Commit.core,coreP1,Prog.size,Prog.size_map,(ModArith.bounds_mulModP 0).2.2,(ModArith.bounds_powModP 0).2.2];omega
  have hx : 1≤X := by dsimp [X];omega
  have hm := mach_cost_le (shape P t) small P.width (120*X) (71000*X) (by dsimp [X] at *;omega) (by dsimp [X] at *;omega)
  change _ ≤ _*X^4
  have hh := Nat.pow_le_pow_right hx (by decide : 2≤4)
  exact hm.trans (by rw [mul_pow,mul_pow];nlinarith only [hh])
end Foundations.OkamotoClosedKey
