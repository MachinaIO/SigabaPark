import Definitions.Def_Foundations_Yao_GroupTables

/-! Regroup four framed replies per gate, including empty and truncated rows. -/
namespace Foundations.Yao.HybridGroup
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM GlueP ElGamalM GGMHM Garbling

def regs : List (Fin 42) := [4,5,6,7]
def one (l : ℕ) : Prog 42 := rdL 0 12 (l+1) regs ⨾ frmL 9 l regs ⨾ frmN 8 9 (GroupTables.tableBits l)
def rows (l m : ℕ) := rep 8 (one l) m

theorem run_one (l : ℕ) (ws : List (List Bool)) (tail : List Bool) (s : Store 42)
    (hn : ws.length = 4) (hw : ∀ w ∈ ws, w.length ≤ l)
    (h0 : s 0 = encodeTuple ws ++ tail) (h12 : s 12 = []) (h9 : s 9 = [])
    (he : ∀ r ∈ regs, s r = []) :
    run (one l) s = Function.update (Function.update s 0 tail) 8 (s 8 ++ frame (encodeTuple ws)) := by
  rcases ws with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,rs⟩⟩⟩⟩⟩ <;> simp at hn
  have h4 := he 4 (by decide)
  have h5 := he 5 (by decide)
  have h6 := he 6 (by decide)
  have h7 := he 7 (by decide)
  let v := Function.update (updApp s regs [a,b,c,d]) (0 : Fin 42) tail
  have h₁ : run (rdL 0 12 (l+1) regs) s = v :=
    run_rdL (by decide) _ _ _ _ s rfl (by decide) (by decide) (fun w hw' => Nat.lt_succ_of_le (hw w hw')) h0 h12
  have hh : ∀ r ∈ regs, (v r).length ≤ l := by
    intro r hr
    simp only [regs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> simp [v,regs,updApp,h4,h5,h6,h7] <;> apply hw <;> simp
  have hv : regs.map v = [a,b,c,d] := by simp [regs,v,updApp,h4,h5,h6,h7]
  have ha : (encodeTuple [a,b,c,d]).length ≤ GroupTables.tableBits l :=
    Glue.length_encodeTuple_le _ _ hw
  let z := Function.update (clrL v regs) (9 : Fin 42) (encodeTuple [a,b,c,d])
  have h₂ : run (frmL 9 l regs) v = z := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) hh,hv]
    simp [v,z,regs,updApp,h9]
  rw [one,run_seq,h₁,run_seq,h₂,run_frmN (by decide) _ _ (by simpa [z] using ha)]
  funext r
  by_cases hr : r ∈ ([0,4,5,6,7,8,9] : List (Fin 42))
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [z,v,regs,clrL,updApp,h4,h5,h6,h7,h9]
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    obtain ⟨a,b,c,d,e,f,g⟩ := hr
    simp [z,v,regs,clrL,updApp,a,b,c,d,e,f,g]

theorem run_rows (l : ℕ) (gs : List (List (List Bool))) (s : Store 42) (tail : List Bool)
    (hg : ∀ ws ∈ gs, ws.length = 4 ∧ ∀ w ∈ ws, w.length ≤ l)
    (h0 : s 0 = (gs.map encodeTuple).flatten ++ tail) (h12 : s 12 = []) (h9 : s 9 = [])
    (he : ∀ r ∈ regs, s r = []) :
    run (rows l gs.length) s = Function.update (Function.update s 0 tail) 8
      (s 8 ++ encodeTuple (gs.map encodeTuple)) := by
  induction gs generalizing s with
  | nil =>
    simp only [List.map_nil,List.flatten_nil,List.nil_append] at h0
    simp [rows,rep,Prog.encodeTuple_nil,← h0,Function.update_eq_self]
  | cons ws gs ih =>
    let rest := (gs.map encodeTuple).flatten ++ tail
    let v := Function.update (Function.update s (0 : Fin 42) rest) 8 (s 8 ++ frame (encodeTuple ws))
    have hb := hg ws (by simp)
    have h₁ : run (one l) s = v := run_one l ws rest s hb.1 hb.2 (by simpa [rest,List.append_assoc] using h0) h12 h9 he
    have h₂ := ih v (fun w hw => hg w (by simp [hw])) (by simp [v,rest]) (by simp [v,h12]) (by simp [v,h9]) (by
      intro r hr; have hh := he r hr
      simp only [regs,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl <;> simp [v,hh])
    change run (one l ⨾ rows l gs.length) s = _
    rw [run_seq,h₁,h₂]
    funext r
    by_cases h : r = 8 <;> by_cases h' : r = 0 <;> simp_all [v,Prog.encodeTuple_cons,List.append_assoc]

theorem certified (l m : ℕ) : (rows l m).LoopFree ∧ (rows l m).CoinFree ∧
    pcount (rows l m) = m*((4*(8*(l+1)+2)+1)+(4*(5*l+2)+1)+(5*GroupTables.tableBits l+2))+1 := by
  have hl : (one l).LoopFree := ⟨lf_rdL ..,lf_frmL ..,lf_frmN ..⟩
  have hc : (one l).CoinFree :=
    Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmN ..⟩⟩
  exact ⟨lf_rep _ hl _,cf_rep _ hc _,by simp only [rows,one,regs,pcount_rep,pcount,pcount_rdL,pcount_frmL,pcount_frmN,List.length_cons,List.length_nil];ring⟩

end Foundations.Yao.HybridGroup
