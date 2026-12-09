import Definitions.Def_Foundations_Yao_OutputRoute

/-! Read the next gate in the primitive circuit encoding and route both active
tokens. This parser handles the pair codec's unframed second index. -/

namespace Foundations.Yao.GateRoute

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open Foundations.GlueP Foundations.ElGamalM Garbling WireRoute

def indices (W : ℕ) : Prog 42 := rdN 5 1 12 (3*W+2) ⨾ rdN 6 5 12 (W+1)

theorem run_indices (W : ℕ) (g : ℕ × ℕ) (gs : GateList) (s : Store 42)
    (hA : g.1 ≤ W) (hB : g.2 ≤ W) (hs : s 1 = encGates (g::gs)) (h5 : s 5 = [])
    (h6 : s 6 = []) (h12 : s 12 = []) :
    run (indices W) s = Function.update (Function.update (Function.update s 1 (encGates gs))
      5 (unary g.2)) 6 (unary g.1) := by
  have he : s 1 = frame (encGate g) ++ encGates gs := hs
  have hp : encGate g = frame (unary g.1) ++ unary g.2 := rfl
  have hl : (encGate g).length < 3*W+2 := by
    rw [hp,List.length_append,MultiTapeTM.length_frame]; simp [unary]; omega
  rw [indices,run_seq,run_rdN (by decide) (by decide) (by decide) _ _ _ _ he h12 hl,
    run_rdN (o := (6 : Fin 42)) (by decide) (by decide) (by decide) (unary g.1) (unary g.2) _ _
      (by simp [h5,hp]) (by simp [h12]) (by simp [unary];omega)]
  funext q
  by_cases h : q = 5
  · subst q; simp
  by_cases h' : q = 6
  · subst q; simp [h6]
  by_cases h'' : q = 1
  · subst q; simp
  · simp [h,h',h'']

def readBoth (n W : ℕ) : Prog 42 :=
  wire n W ⨾ .prim (.copy 3 7) ⨾ .prim (.clear 7) ⨾ .prim (.copy 6 5) ⨾
  wire n W ⨾ .prim (.copy 4 7) ⨾ .prim (.clear 5) ⨾ .prim (.clear 6) ⨾ .prim (.clear 7)

private def reset (s : Store 42) : Store 42 :=
  Function.update (Function.update (Function.update s 5 []) 6 []) 7 []

theorem run_readBoth (n W a b : ℕ) (ws : List (List Bool)) (s : Store 42) (ha : a ≤ W)
    (hb : b ≤ W) (hw : ∀ w ∈ ws, w.length = n) (hne : ws ≠ []) (h8 : s 8 = encodeTuple ws)
    (h6 : s 6 = unary a) (h5 : s 5 = unary b) (h7 : s 7 = []) (h9 : s 9 = []) (h10 : s 10 = []) :
    run (readBoth n W) s = Function.update (Function.update (reset s) 3 (atWire ws a)) 4 (atWire ws b) := by
  let s1 := Function.update s (7 : Fin 42) (s 7 ++ atWire ws a)
  let s2 := Function.update s1 (3 : Fin 42) (s1 7)
  let s3 := Function.update s2 (7 : Fin 42) []
  let s4 := Function.update s3 (6 : Fin 42) (s3 5)
  have hr := run_wire n W a ws s ha hw hne h8 h6 h9 h10
  have hr' := run_wire n W b ws s4 hb hw hne (by simp [s4,s3,s2,s1,h8]) (by simp [s4,s3,s2,s1,h5])
    (by simp [s4,s3,s2,s1,h9]) (by simp [s4,s3,s2,s1,h10])
  rw [readBoth,run_seq,hr]
  simp only [run_seq,run_prim,Prim.apply]
  change Function.update (Function.update (Function.update (Function.update
    (run (wire n W) s4) 4 (run (wire n W) s4 7)) 5 []) 6 []) 7 [] = _
  rw [hr']
  funext q
  by_cases h3 : q = 3
  · subst q; simp [s4,s3,s2,s1,h7,reset]
  by_cases h4 : q = 4
  · subst q; simp [s4,s3,s2,s1,reset]
  by_cases h5' : q = 5
  · subst q; simp [reset]
  by_cases h6' : q = 6
  · subst q; simp [reset]
  by_cases h7' : q = 7
  · subst q; simp [reset]
  · simp [s4,s3,s2,s1,reset,h3,h4,h5',h6',h7']

def gate (n W : ℕ) : Prog 42 := indices W ⨾ readBoth n W

theorem run_gate (n W inputs j : ℕ) (g : ℕ × ℕ) (gs : GateList) (ws : List (List Bool))
    (s : Store 42) (ha : g.1 ≤ W) (hb : g.2 ≤ W) (hw : ∀ w ∈ ws, w.length = n)
    (hlen : ws.length = inputs+1+j) (h8 : s 8 = encodeTuple ws) (h1 : s 1 = encGates (g::gs))
    (h5 : s 5 = []) (h6 : s 6 = []) (h7 : s 7 = []) (h9 : s 9 = []) (h10 : s 10 = []) (h12 : s 12 = []) :
    run (gate n W) s = Function.update (Function.update (Function.update s 1 (encGates gs))
      3 (ws.getD (rd inputs j g.1) [])) 4 (ws.getD (rd inputs j g.2) []) := by
  have hne : ws ≠ [] := by intro h; simp [h] at hlen; omega
  rw [gate,run_seq,run_indices W g gs s ha hb h1 h5 h6 h12,
    run_readBoth n W g.1 g.2 ws _ ha hb hw hne (by simp [h8]) (by simp) (by simp)
      (by simp [h7]) (by simp [h9]) (by simp [h10])]
  simp only [atWire,hlen,rd]
  congr 2
  funext q
  by_cases h : q = 5
  · subst q; simp [reset,h5]
  by_cases h' : q = 6
  · subst q; simp [reset,h6]
  by_cases h'' : q = 7
  · subst q; simp [reset,h7]
  · simp [reset,h,h',h'']

theorem lf_gate (n W : ℕ) : (gate n W).LoopFree :=
  ⟨⟨lf_rdN ..,lf_rdN ..⟩,lf_wire ..,trivial,trivial,trivial,lf_wire ..,trivial,trivial,trivial,trivial⟩

theorem cf_gate (n W : ℕ) : (gate n W).CoinFree := by
  have h := cf_wire n W
  have ha := cf_rdN (5 : Fin 42) 1 12 (3*W+2)
  have hb := cf_rdN (6 : Fin 42) 5 12 (W+1)
  simp only [Prog.CoinFree] at *
  simp [gate,indices,readBoth,Prog.coinFreeB,h,ha,hb]

theorem count_gate (n W : ℕ) : pcount (gate n W) =
    (8*(3*W+2)+2) + (8*(W+1)+2) + 2*(W*(2*n+5)+3*n+8) + 7 := by
  simp only [gate,indices,readBoth,pcount,pcount_rdN,count_wire]
  ring

end Foundations.Yao.GateRoute
