import Definitions.Def_Foundations_RSATDF_GenLaw

/-!
# The RSA key generator machine: the clock

`HX_gProg`: the static bounds of the key generator from the bounded loader's input bound
(`1` bit): every main register stays below `Bend` and the program costs at most `tG`.
`time_mach_le`: the machine `XProg.toMachineB (gProg …) IN OUT 0` runs within `tG + 2 Bend + 6`
steps.
-/

namespace Foundations.RSATDF.Gen

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog

namespace Cfg

variable (c : Cfg)

/-- The start bound. -/
def Bs (ℓ W : ℕ) : ℕ := 1 + W + Prog.lenBound c.P ℓ + Prog.lenBound c.Q W

/-- The primitive count of the coins. -/
def pc (ℓ T : ℕ) : ℕ := pcount (Foundations.DHM.coinsP (k := NM) rR rH (2 * ((ℓ - 1) * T)))

def B1 (ℓ W T : ℕ) : ℕ := c.Bs ℓ W + pc ℓ T + (T + 2)
def B2 (ℓ W T : ℕ) : ℕ := c.B1 ℓ W T + (T + 2)
def Bend (ℓ W T : ℕ) (fb : ℕ × ℕ) : ℕ :=
  c.B2 ℓ W T + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W) + pcount (outP ℓ W)

/-- The time bound of the key generator. -/
def tG (ℓ W T : ℕ) (ew : List Bool) (fb : ℕ × ℕ) : ℕ :=
  pc ℓ T * (2 * (c.Bs ℓ W + pc ℓ T) + 5) +
    (T + 2) * (2 * (c.Bs ℓ W + pc ℓ T + (T + 2)) + 5) +
    (c.B1 ℓ W T * (2 * c.B1 ℓ W T + 3 + c.tBody ℓ W (c.B1 ℓ W T) + 1) + 2) +
    (T + 2) * (2 * (c.B1 ℓ W T + (T + 2)) + 5) +
    (c.B2 ℓ W T * (2 * c.B2 ℓ W T + 3 + c.tBody ℓ W (c.B2 ℓ W T) + 1) + 2) +
    c.tFin ℓ W (c.B2 ℓ W T) fb ew

theorem lf_initCT (T : ℕ) : (initCT T).LoopFree := ⟨trivial, Foundations.DHM.lf_emitW _ _⟩
theorem pcount_initCT (T : ℕ) : pcount (initCT T) = T + 2 := by
  simp only [initCT, pcount, Foundations.DHM.pcount_emitW, List.length_replicate]; ring

/-- **The static bounds of the key generator.** -/
theorem HX_gProg {ℓ W T : ℕ} (ew : List Bool) (fb : ℕ × ℕ) (hℓ : 1 ≤ ℓ) (hℓW : ℓ ≤ W)
    (hew : ew.length = W) :
    c.HX (c.gProg ℓ W T ew fb) (fun _ => 1) (fun _ => c.Bend ℓ W T fb) (c.tG ℓ W T ew fb) := by
  have s1 := HX_M_lfc (c := c) (Foundations.DHM.coinsP rR rH (2 * ((ℓ - 1) * T)))
    (Foundations.DHM.lf_coinsP _ _ _) (A := fun _ => 1) (L := c.Bs ℓ W)
    (fun _ => by unfold Bs; omega)
  have s2 := HX_M_lfc (c := c) (initCT T) (lf_initCT T) (A := fun _ => c.Bs ℓ W + pc ℓ T)
    (L := c.Bs ℓ W + pc ℓ T) (fun _ => le_rfl)
  rw [pcount_initCT] at s2
  have hB1 : W ≤ c.B1 ℓ W T ∧ Prog.lenBound c.P ℓ ≤ c.B1 ℓ W T ∧
      Prog.lenBound c.Q W ≤ c.B1 ℓ W T := by unfold B1 Bs; omega
  have s3 := c.HX_scan (ℓ := ℓ) (W := W) (B := c.B1 ℓ W T) ew (FD := rFDP) (RES := rPR)
    (CMP := rZB) hℓ hℓW hew hB1.1 hB1.2.1 hB1.2.2
  have s4 := HX_M_lfc (c := c) (initCT T) (lf_initCT T) (A := fun _ => c.B1 ℓ W T)
    (L := c.B1 ℓ W T) (fun _ => le_rfl)
  rw [pcount_initCT] at s4
  have s5 := c.HX_scan (ℓ := ℓ) (W := W) (B := c.B2 ℓ W T) ew (FD := rFDQ) (RES := rQR)
    (CMP := rPR) hℓ hℓW hew (by unfold B2; omega) (by unfold B2; omega) (by unfold B2; omega)
  have s6 := HX_fin (c := c) (ℓ := ℓ) (W := W) (B := c.B2 ℓ W T) fb ew hew (by unfold B2; omega)
    (by unfold B2; omega)
  have := HX_seq s1 (HX_seq s2 (HX_seq s3 (HX_seq s4 (HX_seq s5 s6))))
  refine HX_mono this le_rfl (fun _ => le_of_eq (by simp only [Bend, B2, B1])) ?_
  unfold tG pc; simp only [B2, B1]; omega

/-- The machine of the key generator: the bounded loader keeps one input bit. -/
noncomputable def mach (ℓ W T : ℕ) (ew : List Bool) (fb : ℕ × ℕ) : Machine :=
  XProg.toMachineB (c.gProg ℓ W T ew fb) (c.eM rIN) (c.eM rOUT) 0

/-- **The clock of the key generator.** -/
theorem time_mach_le {ℓ W T : ℕ} (ew : List Bool) (fb : ℕ × ℕ) (hℓ : 1 ≤ ℓ) (hℓW : ℓ ≤ W)
    (hew : ew.length = W) :
    (c.mach ℓ W T ew fb).time ≤ c.tG ℓ W T ew fb + 2 * c.Bend ℓ W T fb + 6 := by
  rw [mach, XProg.time_toMachineB, XProg.totalTimeB]
  have hib : Prog.inputBound (c.eM rIN) (0 + 1) ≤ c.vec (fun _ => 1) := by
    intro t
    simp only [Prog.inputBound, Function.update_apply]
    split_ifs with h
    · subst h; simp
    · exact Nat.zero_le _
  obtain ⟨h1, h2⟩ := c.HX_gProg (T := T) ew fb hℓ hℓW hew _ hib
  have h3 := h1 (c.eM rOUT)
  simp only [vec_eM] at h3
  omega

end Cfg

end Foundations.RSATDF.Gen
