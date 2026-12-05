import Definitions.Def_Foundations_ThresholdBLSDisclose

/-! Select entire live roster blocks of different public widths, replacing a hidden block by its own public empty-row encoding. -/
namespace Foundations.ThresholdBLSBlockChoice
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP NumberKit ElGamalM
abbrev W := List Bool
abbrev Spec := ℕ × W
def step (s : Spec) : Prog 42 := .prim (.pop 1 3) ⨾ moveN 4 2 s.1 ⨾
  .ifBit 3 (moveN 41 4 s.1) (.prim (.clear 4) ⨾ emitW 41 s.2)
def scan : List Spec → Prog 42
  | [] => nop 41
  | s::ss => step s ⨾ scan ss
def room (rs : List Spec) := 2*rs.length+2*(rs.map Prod.fst).sum+2
def size (rs : List Spec) := (rs.map fun s => 4*s.1+s.2.length+12).sum
noncomputable def machine (rs : List Spec) := parseM [1,2] (scan rs) (room rs+1) (room rs)
structure Block where
  bit : Bool
  live : W
  hidden : W
def spec (b : Block) : Spec := (b.live.length,b.hidden)
def choose (b : Block) := if b.bit then b.live else b.hidden

theorem exec (rs : List Block) (s : Store 42) (flags : s 1=rs.map Block.bit) (data : s 2=(rs.map Block.live).flatten)
    (empty : s 4=[]) : run (scan (rs.map spec)) s 41=s 41++(rs.map choose).flatten := by
  induction rs generalizing s with
  | nil => simp [scan]
  | cons b rs ih =>
    let a := run (step (spec b)) s
    have hf : s 1=b.bit::rs.map Block.bit := flags
    have hd' : s 2=b.live++(rs.map Block.live).flatten := data
    have h : a 1=rs.map Block.bit ∧ a 2=(rs.map Block.live).flatten ∧ a 4=[] ∧ a 41=s 41++choose b := by
      cases e : b.bit <;> simp [a,step,spec,run_seq,run_prim,Prim.apply,run_ifBit,hf,hd',hd,e,empty,choose,run_emitW,
        run_moveN (by decide : (4:Fin 42)≠2),run_moveN (by decide : (41:Fin 42)≠4)]
    change run (scan (rs.map spec)) a 41=_
    rw [ih a h.1 h.2.1 h.2.2.1,h.2.2.2]
    simp [List.append_assoc]

theorem flags (rs : List Spec) : (scan rs).LoopFree ∧ (scan rs).CoinFree ∧ (scan rs).pcount≤1+size rs := by
  induction rs with
  | nil => exact ⟨trivial,rfl,by simp [scan,pcount,nop,size]⟩
  | cons r rs ih =>
    have a := NextBitHandler.moveFlags (4:Fin 42) 2 r.1
    have b := NextBitHandler.moveFlags (41:Fin 42) 4 r.1
    have st : (step r).LoopFree ∧ (step r).CoinFree ∧ (step r).pcount≤4*r.1+r.2.length+12 := by
      exact ⟨⟨trivial,a.1,b.1,trivial,DHM.lf_emitW ..⟩,by
        simp only [step,CoinFree,coinFreeB,Bool.true_and,Bool.and_eq_true]
        exact ⟨coinFree_moveN ..,coinFree_moveN ..,coinFree_emitW ..⟩,by simp [step,pcount,DHM.pcount_emitW,a.2,b.2];omega⟩
    exact ⟨⟨st.1,ih.1⟩,by simpa [scan,CoinFree,coinFreeB] using And.intro st.2.1 ih.2.1,by
      have hh := ih.2.2
      simp only [scan,pcount,size,List.map_cons,List.sum_cons] at hh ⊢;omega⟩

theorem run (rs : List Block) :
    (machine (rs.map spec)).run (encodeTuple [rs.map Block.bit,(rs.map Block.live).flatten])=
      PMF.pure ((rs.map choose).flatten) := by
  have len : ((rs.map Block.live).flatten).length=((rs.map spec).map Prod.fst).sum := by
    simp [List.length_flatten,spec,List.map_map,Function.comp_def]
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags _).1 (flags _).2.1 _ _ [_,_] rfl
    (by intro x hx;simp at hx;rcases hx with rfl|rfl <;> simp only [room,List.length_map,len] <;> omega)
    (by simp only [GGM.length_encodeTuple',room,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
        List.length_cons,List.length_nil,List.length_map,len];omega)]
  exact congrArg PMF.pure (exec rs _ rfl rfl rfl)

theorem cost (rs : List Spec) :
    (machine rs).cost≤GGMHM.KM*(room rs+2*(8*(room rs+1)+2)+(1+size rs)+2)^2 := by
  apply (cost_parseM_le _ (flags rs).1 _ _).trans
  have h := (flags rs).2.2
  gcongr <;> first | exact h | decide

end Foundations.ThresholdBLSBlockChoice
