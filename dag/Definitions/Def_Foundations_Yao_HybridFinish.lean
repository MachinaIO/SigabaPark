import Definitions.Def_Foundations_Yao_HybridGroup
import Definitions.Def_Foundations_Yao_HandlerSeed

/-! Serialize the successful hybrid answer and its consumed one-shot state. -/
namespace Foundations.Yao.HybridFinish
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM GlueP ElGamalM GGMHM Garbling

def emit (B : ℕ) := frmL (9 : Fin 42) B [1,8] ⨾ frmL 10 (4*B+2) [9,2] ⨾
  .prim (.snoc 11 true) ⨾ frmL 41 (10*B+6) [10,11]
def prog (l m B : ℕ) := rdL (0 : Fin 42) 12 (B+1) [1,2] ⨾ HybridGroup.rows l m ⨾ emit B
noncomputable def machine (l m B : ℕ) := pM (prog l m B) (5*B+2)

theorem shape (l m B : ℕ) : (prog l m B).LoopFree ∧ (prog l m B).CoinFree := by
  have h := HybridGroup.certified l m
  exact ⟨⟨lf_rdL ..,h.1,lf_frmL ..,lf_frmL ..,trivial,lf_frmL ..⟩,
    Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,Bool.and_eq_true_iff.mpr ⟨h.2.1,
      Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,
        Bool.and_eq_true_iff.mpr ⟨rfl,cf_frmL ..⟩⟩⟩⟩⟩⟩

theorem run_machine (l B : ℕ) (c toks : List Bool) (gs : List (List (List Bool)))
    (hg : ∀ ws ∈ gs, ws.length = 4 ∧ ∀ w ∈ ws, w.length ≤ l)
    (hc : c.length ≤ B) (hx : toks.length ≤ B) (ht : (encodeTuple (gs.map encodeTuple)).length ≤ B) :
    let tabs := gs.map encodeTuple
    (machine l gs.length B).run (encodeTuple [c,toks] ++ tabs.flatten) =
      PMF.pure (HandlerSeed.pack (encodeTuple [encodeTuple [c,encodeTuple tabs],toks],true)) := by
  intro tabs
  let x := encodeTuple [c,toks] ++ tabs.flatten
  let s := inputStore (0 : Fin 42) x
  let u := Function.update (updApp s [1,2] [c,toks]) (0 : Fin 42) tabs.flatten
  let v := Function.update (Function.update u (0 : Fin 42) []) 8 (encodeTuple tabs)
  have hflat (ts : List (List Bool)) : ts.flatten.length ≤ (encodeTuple ts).length := by
    induction ts with
    | nil => simp [Prog.encodeTuple_nil]
    | cons t ts ih => simp only [List.flatten_cons,List.length_append,Prog.encodeTuple_cons,MultiTapeTM.length_frame];omega
  have hxx : x.length ≤ 5*B+2 := by
    have := hflat tabs
    change (encodeTuple tabs).length ≤ B at ht
    simp only [x,List.length_append,PRFMAC.length_two];omega
  have h₁ : run (rdL 0 12 (B+1) [1,2]) s = u := by
    apply run_rdL (by decide) _ _ _ tabs.flatten _ rfl (by decide) (by decide)
    · intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl <;> omega
    · rfl
    · rfl
  have h₂ : run (HybridGroup.rows l gs.length) u = v := by
    rw [HybridGroup.run_rows _ _ _ [] hg (by simp [u,tabs]) (by simp [u,s,updApp,inputStore])
      (by simp [u,s,updApp,inputStore]) (by
      intro r hr
      simp only [HybridGroup.regs,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl <;> simp [u,s,updApp,inputStore])]
    simp [u,v,s,updApp,inputStore,tabs]
  let circ := encodeTuple [c,encodeTuple tabs]
  let ans := encodeTuple [circ,toks]
  let v₁ := Function.update (clrL v [1,8]) (9 : Fin 42) circ
  let v₂ := Function.update (clrL v₁ [9,2]) (10 : Fin 42) ans
  have hcir : circ.length ≤ 4*B+2 := by change (encodeTuple tabs).length ≤ B at ht; simp only [circ,PRFMAC.length_two];omega
  have hans : ans.length ≤ 10*B+6 := by simp only [ans,PRFMAC.length_two];omega
  have h₃ : run (frmL 9 B [1,8]) v = v₁ := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> simp [v,u,s,updApp,inputStore,tabs,hc,ht])]
    simp [v₁,circ,v,u,s,updApp,inputStore]
  have h₄ : run (frmL 10 (4*B+2) [9,2]) v₁ = v₂ := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> simp [v₁,clrL,v,u,s,updApp,inputStore,hcir] <;> omega)]
    simp [v₂,v₁,ans,v,u,s,clrL,updApp,inputStore]
  rw [machine,run_pM _ (shape ..).1 (shape ..).2 _ _ hxx]
  change PMF.pure (run (prog l gs.length B) s 41) = _
  rw [prog,run_seq,h₁,run_seq,h₂,emit,run_seq,h₃,run_seq,h₄,run_seq,run_prim]
  rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> simp [Prim.apply,v₂,v₁,v,u,s,clrL,updApp,inputStore,hans])]
  simp [Prim.apply,v₂,v₁,v,u,s,clrL,updApp,inputStore,HandlerSeed.pack,ans,circ]

theorem cost_machine (l m B : ℕ) : (machine l m B).cost ≤ KM*(5*B+2+
    (2*(8*(B+1)+2)+1+(m*((4*(8*(l+1)+2)+1)+(4*(5*l+2)+1)+(5*GroupTables.tableBits l+2))+1)+
    (2*(5*B+2)+1)+(2*(5*(4*B+2)+2)+1)+1+(2*(5*(10*B+6)+2)+1))+1)^2 := by
  apply (cost_pM_le _ (shape ..).1 _).trans
  apply le_of_eq
  simp only [prog,emit,pcount,pcount_rdL,pcount_frmL,(HybridGroup.certified ..).2.2,List.length_cons,List.length_nil]
  ring

end Foundations.Yao.HybridFinish
