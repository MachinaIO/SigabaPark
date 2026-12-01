import Definitions.Def_Foundations_ThresholdBLSVictimPrefix
import Definitions.Def_Foundations_ThresholdBLSSource
import Definitions.Def_Foundations_Cascade_PacketRoute

/-! Read the unary dimensions of a source choice on tape and look up a public
parameter packet. The table has one entry per pair of dimensions. -/
namespace Foundations.ThresholdBLSDimensionTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP NumberKit ElGamalM
open ThresholdBLSSource
abbrev W := List Bool

def scan (src : Fin 42) (branch : ℕ → Prog 42) (start : ℕ) : ℕ → Prog 42
  | 0 => .ifBlank src (branch start) (.prim (.clear 41))
  | t+1 => .ifBlank src (branch start) (.prim (.pop src 5) ⨾ scan src branch (start+1) t)

def table (N D : ℕ) (entry : ℕ → ℕ → W) :=
  scan 1 (fun n => scan 2 (fun d => putW 41 (entry n d)) 0 D) 0 N

noncomputable def machine (N D B : ℕ) (entry : ℕ → ℕ → W) :=
  parseM [1,2,3,4] (table N D entry) (B+1) B

theorem scanned (src : Fin 42) (hs : src≠5) (br : ℕ → Prog 42)
    (start fuel : ℕ) (s : Store 42) (v : W) (ctx : Store 42 → Prop) (ok : ctx s)
    (stable : ∀ y,ctx y → ctx ((Prim.pop src 5).apply y))
    (hlen : (s src).length≤fuel)
    (ans : ∀ y,ctx y → run (br (start+(s src).length)) y 41=v) :
    run (scan src br start fuel) s 41=v := by
  induction fuel generalizing start s with
  | zero =>
    have h : s src=[] := List.length_eq_zero_iff.mp (by omega)
    simpa [scan,run_ifBlank,h] using ans s ok
  | succ t ih =>
    cases hw : s src with
    | nil => simpa [scan,run_ifBlank,hw] using ans s ok
    | cons b bs =>
      let y := (Prim.pop src (5:Fin 42)).apply s
      have hy : y src=bs := by simp [y,Prim.apply,hs,hw]
      simp only [scan,run_ifBlank,hw,List.cons_ne_nil,ite_false,run_seq,run_prim]
      apply ih (start+1) y (stable s ok)
      · simp_all
      · simpa [hy,hw,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ans

theorem lookup (N D : ℕ) (entry : ℕ → ℕ → W) (s : Store 42)
    (n d : ℕ) (h₁ : (s 1).length=n) (h₂ : (s 2).length=d) (hn : n≤N) (hd : d≤D) :
    run (table N D entry) s 41=entry n d := by
  apply scanned 1 (by decide) _ 0 N s _ (fun y => (y 2).length=d) h₂
    (by intro y hy;simpa [Prim.apply] using hy) (by omega)
  intro y hy
  simp only [Nat.zero_add,h₁]
  apply scanned 2 (by decide) _ 0 D y _ (fun _ => True) trivial (by simp) (by omega)
  simp [run_putW,hy]

theorem shape (src : Fin 42) (br : ℕ → Prog 42) (a f L : ℕ)
    (h : ∀ j,a≤j → j≤a+f → (br j).LoopFree ∧ (br j).CoinFree ∧ (br j).pcount≤L) :
    (scan src br a f).LoopFree ∧ (scan src br a f).CoinFree ∧
      (scan src br a f).pcount≤(f+1)*(L+4) := by
  induction f generalizing a with
  | zero =>
    obtain ⟨hl,hc,hp⟩ := h a le_rfl (by omega)
    exact ⟨⟨hl,trivial⟩,by simpa [scan,CoinFree,coinFreeB] using hc,by simp [scan,pcount];omega⟩
  | succ f ih =>
    obtain ⟨hl,hc,hp⟩ := h a le_rfl (by omega)
    obtain ⟨tl,tc,tp⟩ := ih (a+1) (fun j lo hi => h j (by omega) (by omega))
    refine ⟨⟨hl,trivial,tl⟩,by simpa [scan,CoinFree,coinFreeB] using And.intro hc tc,?_⟩
    simp only [scan,pcount,Nat.succ_mul] at *
    omega

def size (N D L : ℕ) := (N+1)*((D+1)*(L+6)+4)
theorem bounds (N D L : ℕ) (entry : ℕ → ℕ → W) (h : ∀ n≤N,∀ d≤D,(entry n d).length≤L) :
    (table N D entry).LoopFree ∧ (table N D entry).CoinFree ∧ (table N D entry).pcount≤size N D L := by
  apply shape
  intro n _ hn
  apply shape
  intro d _ hd
  refine ⟨?_,?_,?_⟩
  · exact loopFree_putW ..
  · exact coinFree_putW ..
  · have := h n (by omega) d (by omega)
    rw [pcount_putW];omega

theorem run_choice (N D B L : ℕ) (entry : ℕ → ℕ → W) (h : ∀ n≤N,∀ d≤D,(entry n d).length≤L)
    (c : Choice) (hn : c.n≤N) (hd : c.d≤D) (hb : c.word.length≤B) :
    (machine N D B entry).run c.word=PMF.pure (entry c.n c.d) := by
  let fs := [List.replicate c.n true,List.replicate c.d true,c.bits,c.state]
  have len : (encodeTuple fs).length≤B := hb
  rw [machine,Choice.word,run_parseM _ (by unfold Reserved;decide) _ (bounds N D L entry h).1
    (bounds N D L entry h).2.1 _ _ fs rfl (by intro x hx; have := (Cascade.PacketRoute.field_len fs x hx).trans len;omega) len]
  apply congrArg PMF.pure
  exact lookup N D entry _ c.n c.d (by simp [fs,ld,updApp]) (by simp [fs,ld,updApp]) hn hd

theorem cost (N D B L : ℕ) (entry : ℕ → ℕ → W) (h : ∀ n≤N,∀ d≤D,(entry n d).length≤L) :
    (machine N D B entry).cost≤GGMHM.KM*(B+4*(8*(B+1)+2)+size N D L+2)^2 := by
  apply (cost_parseM_le _ (bounds N D L entry h).1 _ _).trans
  have := (bounds N D L entry h).2.2
  gcongr
  decide

end Foundations.ThresholdBLSDimensionTape
