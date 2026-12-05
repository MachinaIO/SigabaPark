import Definitions.Def_Foundations_CramerShoup_RedQueryPhase
import Definitions.Def_Foundations_CramerShoup_RedQueryBound
import Definitions.Def_Foundations_EtM_RedCost
import Definitions.Def_Foundations_CramerShoup_RedCipherQuery

/-! # Admission and query preparation for the AE encryption channel -/
namespace Foundations.CSM.AEGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR EtMM ElGamalM
variable (C : CramerShoup.Comp)

theorem admission (p : Cipher.Params) (b : Bool) (q marker : List Bool) :
    gA (encFinset p.msgLens).length p.msgLens marker q =
      ((CPACipher.lorPair p b q).isSome && decide (marker ≠ [])) := by
  unfold gA CPACipher.lorPair parseW
  rcases decodeArgs 2 q with _ | ⟨_ | ⟨m, _ | ⟨n, _ | tail⟩⟩⟩ <;> try rfl
  by_cases h : m.length ∈ p.msgLens
  · by_cases he : m.length = n.length
    · have hn : n.length ∈ p.msgLens := he ▸ h
      have hle := le_length_encFinset hn
      simp [Cipher.IsMsg,HasLen,h,he,hn,hle,outC,outT]
    · by_cases hle : n.length ≤ (encFinset p.msgLens).length <;>
        simp [Cipher.IsMsg,HasLen,h,he,hle,outC,outT]
  · simp [Cipher.IsMsg,HasLen,h,outC,outT]

def program (lim : ℕ) := stA (Nb C) (encFinset C.p.msgLens).length lim (C.p.msgLens.sort (· ≤ ·))

theorem at_gate (ops : ℕ) (Mc : Machine) (lim B : ℕ) (q x marker : List Bool)
    (hx : x.length < Nb C) (hB : x.length ≤ B) (hm : marker.length ≤ B) :
    QueryPhase.At (QueryPhase.view ops Mc (program C lim))
      (timeBoundT (program C lim) (fun _ => B)) (G Mc q (Function.update (lv [] marker) 39 x))
      (pure (G Mc q (vA (encFinset C.p.msgLens).length lim C.p.msgLens marker x))) := by
  have hh := QueryPhase.at_view ops Mc (program C lim) (lf_stA ..) (cf_stA ..) B q
    (Function.update (lv [] marker) 39 x) (fits_upd (fits_lv (by simp) hm) 39 hB)
  simpa only [program,run_stA _ _ _ _ _ _ hx] using hh

theorem request (hdom : C.pC.msgLens = C.p.msgLens) (lim : ℕ) (b : Bool) (q marker : List Bool) :
    vA (encFinset C.p.msgLens).length lim C.p.msgLens marker q 36 =
      (if (CPACipher.lorPair C.pC b q).isSome && decide (marker ≠ []) then
        MultiTapeTM.frame q ++ List.replicate lim true else []) := by
  have h := admission C.pC b q marker
  rw [hdom] at h
  simp [vA,h]

theorem count (lim : ℕ) (hl : lim ≤ nn C) :
    pcount (program C lim) ≤ 100*(nn C+1) := by
  have h := pcount_stA (Nb C) (encFinset C.p.msgLens).length lim (C.p.msgLens.sort (· ≤ ·))
  have := sum_le_encFinset C.p.msgLens
  unfold program
  apply h.trans
  unfold nn Nb Sz at *; omega

def dummy (lim : ℕ) : Prog 42 :=
  .ifBit 29 (Prog.nop 36) (NumberKit.emitW 36 (MultiTapeTM.frame [] ++ List.replicate lim true))

def routed (gate : Bool) (q : List Bool) := if gate then q else []

theorem dummy_run (lim : ℕ) (q marker : List Bool) :
    let g := gA (encFinset C.p.msgLens).length C.p.msgLens marker q
    let v := vA (encFinset C.p.msgLens).length lim C.p.msgLens marker q
    run (dummy lim) v = Function.update v 36 (MultiTapeTM.frame (routed g q) ++ List.replicate lim true) := by
  intro g v
  funext i
  by_cases h : g = true <;> by_cases hi : i = 36 <;>
    simp_all [dummy,run_ifBit,run_nop,NumberKit.run_emitW,v,vA,g,routed,Function.update_apply]

noncomputable def send (Mc : Machine) (lim : ℕ) :=
  (QueryPhase.view 2 Mc (program C lim)).seq <|
    (QueryPhase.view 2 Mc (dummy lim)).seq (queryPhase (0 : Fin 2) (eQ Mc))

def time (lim B : ℕ) := timeBoundT (program C lim) (fun _ => B) +
  (timeBoundT (dummy lim) (fun _ => B) + queryTime B lim)

theorem forward (Mc : Machine) (lim B : ℕ) (q x marker : List Bool)
    (hx : x.length < Nb C) (hm : marker.length ≤ B) (hB : 2*x.length+lim+1 ≤ B) :
    let g := gA (encFinset C.p.msgLens).length C.p.msgLens marker x
    let v := vA (encFinset C.p.msgLens).length lim C.p.msgLens marker x
    let w := routed g x
    let ready := Function.update v 36 (MultiTapeTM.frame w ++ List.replicate lim true)
    QueryPhase.At (send C Mc lim) (time C lim B) (G Mc q (Function.update (lv [] marker) 39 x))
      ((fun a : List Bool => G Mc q (Function.update ready 37 (a.take lim))) <$>
        ProbOracleComp.query ((0 : Fin 2),w)) := by
  intro g v w ready
  apply QueryPhase.thenPure (at_gate C 2 Mc lim B q x marker hx (by omega) hm)
  have fit : Tape.Fits v (fun _ => B) := by
    intro j
    by_cases h2 : j = 2 <;> by_cases h29 : j = 29 <;> by_cases h36 : j = 36 <;>
      cases hg : gA (encFinset C.p.msgLens).length C.p.msgLens marker x <;>
      simp_all [v,vA,EtMM.flagW,length_frame] <;> omega
  have hd := QueryPhase.at_view 2 Mc (dummy lim) (show (dummy lim).LoopFree from
    ⟨trivial,DHM.lf_emitW ..⟩) (cf_ifBit (cf_nop _) (NumberKit.coinFree_emitW ..)) B q v fit
  rw [dummy_run] at hd
  apply QueryPhase.thenPure hd
  apply QueryPhase.at_query
  · simp [w,g]
  · dsimp [w,routed]; split <;> simp_all <;> omega
  · simp [vA]
  · simp [vA]

theorem routed_oracle (hdom : C.pC.msgLens = C.p.msgLens) (b : Bool) (k q marker : List Bool)
    (hist : List (List Bool)) (hmark : marker ≠ [] ↔ hist = []) :
    let g := gA (encFinset C.p.msgLens).length C.p.msgLens marker q
    AE.ccaOracle C.pC C.e true b k (0,routed g q) hist = AE.ccaOracle C.pC C.e true b k (0,q) hist := by
  intro g
  have ha := admission C.pC b q marker
  rw [hdom] at ha
  by_cases hh : hist = []
  · subst hist
    have hm := hmark.mpr rfl
    cases he : CPACipher.lorPair C.pC b q with
    | some m =>
      have hg : g = true := by simp [g,ha,he,hm]
      simp [routed,hg]
    | none =>
      have hg : g = false := by simp [g,ha,he]
      have hd : decodeArgs 2 [] = none := by
        cases h : decodeArgs 2 [] with
        | none => rfl
        | some xs =>
          have eq := EtM.decodeArgs_some h
          cases xs with
          | nil => simp at eq
          | cons x xs => simp [encodeTuple_cons,MultiTapeTM.frame] at eq
      have emp : CPACipher.lorPair C.pC b [] = none := by simp [CPACipher.lorPair,hd]
      simp [routed,hg,AE.ccaOracle,he,emp]
  · simp [AE.ccaOracle,hh]

theorem hybrid (hdom : C.pC.msgLens = C.p.msgLens) (b flag : Bool)
    (v w tag k q marker : List Bool) (hist : List (List Bool)) (hmark : marker ≠ [] ↔ hist = [])
    (dq : List Bool → PMF (List Bool)) (bad : List Bool → Prop) :
    let wrap := fun c => encodeTuple [v,w,tag,c]
    let g := gA (encFinset C.p.msgLens).length C.p.msgLens marker q
    CramerShoup.hybO C b v w tag k dq bad (PKE.encOp,q) (hist.map wrap,flag) =
      (AE.ccaOracle C.pC C.e true b k (0,routed g q) hist).map
        fun (a,cs) => (if cs = hist then [] else wrap a,cs.map wrap,flag) := by
  dsimp only
  rw [routed_oracle C hdom b k q marker hist hmark]
  exact forward_encQuery C hdom b flag v w tag k q hist dq bad

end Foundations.CSM.AEGate
