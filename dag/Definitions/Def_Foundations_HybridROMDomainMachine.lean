import Definitions.Def_Foundations_HybridROMDomainTest
import Definitions.Def_Foundations_Cascade_CacheLookup
import Definitions.Def_Foundations_SigmaVectorContinuation

/-! # Clocked preimage test used in the TDF encapsulation reductions
The checker pays for a public domain test and a public image evaluation.
Its final equality check rejects out-of-domain words even if their image
collides with the challenge header. The domain machine writes [] on rejection
and [true] on acceptance. -/
namespace Foundations.HybridROMDomainMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP
def verdict : Prog 42 := .ifBlank 2 (putW 41 [false]) (.prim (.eq 1 3 41))
def swap (n : ℕ) : Prog 42 := frmL 41 n [2,1,3]
noncomputable def compareM (n : ℕ) := parseM [1,2,3] verdict (n+1) n
noncomputable def swapM (n : ℕ) := parseM [1,2,3] (swap n) (n+1) n
theorem lf : verdict.LoopFree := ⟨loopFree_putW ..,trivial⟩
theorem cf : verdict.CoinFree := by simpa [verdict,CoinFree,coinFreeB] using coinFree_putW (k:=42) 41 [false]
def flag (b : Bool) : List Bool := if b then [true] else []

theorem compare_run (n : ℕ) (b : Bool) (y z : List Bool) (h : (encodeTuple [y,flag b,z]).length ≤ n) :
    (compareM n).run (encodeTuple [y,flag b,z])=PMF.pure [b && decide (y=z)] := by
  rw [compareM,run_parseM _ (by unfold Reserved;decide) _ lf cf _ _ _ rfl _ h]
  · cases b <;> simp [verdict,flag,run_ifBlank,ld,updApp,run_putW,run_prim,Prim.apply]
  · intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    simp only [PRFMAC.length_three] at h
    rcases hw with rfl|rfl|rfl <;> omega

theorem swap_run (n : ℕ) (a b c : List Bool) (h : (encodeTuple [a,b,c]).length ≤ n) :
    (swapM n).run (encodeTuple [a,b,c])=PMF.pure (encodeTuple [b,a,c]) := by
  have len := h;rw [PRFMAC.length_three] at len
  rw [swapM,swap,run_parseM _ (by unfold Reserved;decide) _ (lf_frmL ..) (cf_frmL ..) _ _ _ rfl _ h]
  · rw [run_frmL _ _ _ _ (by decide) (by decide) (by simp [ld,updApp];omega)]
    simp [ld,updApp]
  · simp;omega

abbrev W := List Bool
def job (dom eval y : W) := encodeTuple [dom,eval,y]
noncomputable def machine (n : ℕ) (D F : Machine) :=
  (Carry.onFirst D n).andThenLin ((swapM n).andThenLin ((Carry.onFirst F n).andThenLin (compareM n)))

theorem run (n : ℕ) (D F : Machine) (dom eval img y : W) (ok : Bool)
    (hd : D.run dom=PMF.pure (flag ok)) (hf : F.run eval=PMF.pure img)
    (h₁ : (job dom eval y).length≤n) (h₂ : (job (flag ok) eval y).length≤n)
    (h₃ : (job img (flag ok) y).length≤n) :
    (machine n D F).run (job dom eval y)=PMF.pure [ok && decide (img=y)] := by
  have swapLen : (encodeTuple [eval,flag ok,y]).length ≤ n := by
    simpa [job,PRFMAC.length_three,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h₂
  unfold job at *
  rw [machine,Machine.run_andThenLin,show encodeTuple [dom,eval,y]=MultiTapeTM.frame dom++encodeTuple [eval,y] from rfl,Carry.run_onFirst _ _ dom (encodeTuple [eval,y]) h₁,hd,PMF.pure_map,
    PMF.pure_bind,Machine.run_andThenLin,show MultiTapeTM.frame (flag ok)++encodeTuple [eval,y] =
    encodeTuple [flag ok,eval,y] from rfl,swap_run _ _ _ _ h₂,PMF.pure_bind,Machine.run_andThenLin,show encodeTuple [eval,flag ok,y]=MultiTapeTM.frame eval++encodeTuple [flag ok,y] from rfl,
    Carry.run_onFirst _ _ eval (encodeTuple [flag ok,y]) swapLen,hf,PMF.pure_map,PMF.pure_bind]
  exact compare_run _ _ _ _ h₃

theorem uniform : ∃ K d : ℕ, ∀ n (D F : Machine),
    (machine n D F).cost ≤ K*(n+1)^d*D.cost*F.cost := by
  have cmp (n : ℕ) : (compareM n).cost ≤ KM*(100*(n+1))^2 := by
    apply (cost_parseM_le _ lf _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [verdict,pcount];omega
  have sw (n : ℕ) : (swapM n).cost ≤ KM*(100*(n+1))^2 := by
    apply (cost_parseM_le _ (lf_frmL ..) _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [swap,pcount_frmL];omega
  refine ⟨500000^3*15921404^2*KM^2*100^4,6,?_⟩
  intro n D F
  have cf (M : Machine) : (Carry.onFirst M n).cost ≤ 15921404*(n+1)*M.cost :=
    (Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_right _ (by unfold Carry.onFirstFactor;omega))
  unfold machine
  apply (Machine.cost_andThenLin_le_mul ..).trans
  calc _ ≤ 500000*(15921404*(n+1)*D.cost)*(500000*(KM*(100*(n+1))^2)*
            (500000*(15921404*(n+1)*F.cost)*(KM*(100*(n+1))^2))) := by
            gcongr
            · exact cf D
            · apply (Machine.cost_andThenLin_le_mul ..).trans; gcongr
              · exact sw n
              · apply (Machine.cost_andThenLin_le_mul ..).trans; gcongr
                · exact cf F
                · exact cmp n
       _ = _ := by ring
end Foundations.HybridROMDomainMachine
