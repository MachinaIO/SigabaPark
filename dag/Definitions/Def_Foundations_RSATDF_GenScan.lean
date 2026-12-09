import Definitions.Def_Foundations_RSATDF_GenBounds

/-!
# The RSA key generator machine: one round of the prime scans

Registers of the key generator (`Fin NM`, `NM = 39`): `0` input, `1` output, `2` coins `R`,
`3` coin helper, `4` loop counter, `5` candidate `C`, `6`, `7` the inputs `A1`, `A2` of `Q`,
`8`, `9` the flags `FP`, `FQ`, `10` the result `DO` of `Q`, `11` the comparison flag `EQF`,
`12`, `13` the found flags `FDP`, `FDQ`, `14`, `15` the primes `PR`, `QR`, `16` an always blank
register `ZB`, `17 … 22` the registers of the final arithmetic, `23 … 38` scratch of `mulModP`.

One round of a scan (`body … FD RES CMP`): build the candidate `C = (next ℓ − 1 coins) ++ [1]`
(`buildC`; its value is `2^{ℓ−1} + val chunk`, in `ℓ` bits), `FP := P(C)` (`callP`), build
`A1 = e` and `A2 = C` with its low bit cleared, padded to `W` bits (`buildA`), `FQ := Q(A1, A2)`
flag (`callQ`), then (`post`) if `FD` is blank, `FP`, `FQ` hold and `C ≠ CMP`: `RES := C`,
`FD := [1]`; finally clear the scratch registers `scr`. The round acts on the register file as
`scanStep` (`run_body`).
-/

namespace Foundations.RSATDF.Gen

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog

/-! ### Registers -/

def rIN : Fin NM := 0
def rOUT : Fin NM := 1
def rR : Fin NM := 2
def rH : Fin NM := 3
def rCT : Fin NM := 4
def rC : Fin NM := 5
def rA1 : Fin NM := 6
def rA2 : Fin NM := 7
def rFP : Fin NM := 8
def rFQ : Fin NM := 9
def rDO : Fin NM := 10
def rEQF : Fin NM := 11
def rFDP : Fin NM := 12
def rFDQ : Fin NM := 13
def rPR : Fin NM := 14
def rQR : Fin NM := 15
def rZB : Fin NM := 16

/-- The scratch registers of a round. -/
def scr : List (Fin NM) := [rC, rA1, rA2, rFP, rFQ, rDO, rEQF]

/-- A register file with the scratch registers of a round cleared. -/
def clean (r : Regs) : Regs := fun t => if t ∈ scr then [] else r t

/-! ### The main programs of a round -/

/-- `n` coins from `R` onto `C`, then a top bit `1`. -/
def chunk : ℕ → Prog NM
  | 0 => .prim (.snoc rC true)
  | n + 1 => .seq (.prim (.snocHead rC rR)) (.seq (.prim (.tail rR)) (chunk n))

/-- `C := (first m coins) ++ [1]`. -/
def buildC (m : ℕ) : Prog NM := .seq (.prim (.clear rC)) (chunk m)

/-- `A1 := ew`, `A2 := C` with its low bit cleared, padded by `W − ℓ` zeros. -/
def buildA (ℓ W : ℕ) (ew : List Bool) : Prog NM :=
  .seq (.prim (.clear rA1)) (.seq (NumberKit.emitW rA1 ew) (.seq (.prim (.clear rA2))
    (.seq (.prim (.copy rA2 rC)) (.seq (.prim (.tail rA2)) (.seq (.prim (.cons rA2 false))
      (NumberKit.emitW rA2 (List.replicate (W - ℓ) false)))))))

/-- `RES := C`, `FD := [1]`. -/
def setRes (FD RES : Fin NM) : Prog NM :=
  .seq (.prim (.copy RES rC)) (.seq (.prim (.clear FD)) (.prim (.snoc FD true)))

/-- The end of a round. -/
def post (FD RES CMP : Fin NM) : Prog NM :=
  .seq (.prim (.eq rC CMP rEQF))
    (.seq (.ifBlank FD (.ifBit rFP (.ifBit rFQ (.ifBit rEQF (nop rC) (setRes FD RES)) (nop rC))
      (nop rC)) (nop rC)) (clears rC scr))

/-! ### Their runs -/

theorem run_chunk : ∀ (n : ℕ) (r : Regs), Prog.run (chunk n) r =
    Function.update (Function.update r rC (r rC ++ (r rR).take n ++ [true])) rR ((r rR).drop n)
  | 0, r => by
    funext t
    simp only [chunk, run_prim, Prim.apply, List.take_zero, List.append_nil, List.drop_zero]
    have hCR : rC ≠ rR := by decide
    by_cases h : t = rR
    · subst h; simp [Function.update_apply, hCR.symm]
    · simp [Function.update_apply, h]
  | n + 1, r => by
    rw [chunk, run_seq, run_seq, run_prim, run_prim, run_chunk n]
    simp only [Prim.apply]
    have hCR : rC ≠ rR := by decide
    funext t
    by_cases h1 : t = rR
    · subst h1
      simp only [Function.update_self, Function.update_of_ne hCR.symm]
      rcases r rR with _ | ⟨b, u⟩ <;> simp
    · by_cases h2 : t = rC
      · subst h2
        simp only [Function.update_self, Function.update_of_ne hCR, Function.update_of_ne hCR.symm]
        rcases r rR with _ | ⟨b, u⟩ <;> simp [List.take_succ_cons]
      · simp only [Function.update_of_ne h2, Function.update_of_ne h1]

theorem run_buildC (m : ℕ) (r : Regs) : Prog.run (buildC m) r =
    Function.update (Function.update r rC ((r rR).take m ++ [true])) rR ((r rR).drop m) := by
  rw [buildC, run_seq, run_prim, run_chunk]
  simp only [Prim.apply]
  have hCR : rC ≠ rR := by decide
  funext t
  by_cases h1 : t = rR
  · subst h1; simp [Function.update_apply, hCR.symm]
  · by_cases h2 : t = rC
    · subst h2; simp [Function.update_apply, hCR, hCR.symm]
    · simp [Function.update_apply, h1, h2]

theorem run_buildA (ℓ W : ℕ) (ew : List Bool) (r : Regs) : Prog.run (buildA ℓ W ew) r =
    Function.update (Function.update r rA1 ew) rA2
      (false :: (r rC).tail ++ List.replicate (W - ℓ) false) := by
  simp only [buildA, run_seq, run_prim, NumberKit.run_emitW, Prim.apply]
  have h12 : rA1 ≠ rA2 := by decide
  have hC2 : rC ≠ rA2 := by decide
  have hC1 : rC ≠ rA1 := by decide
  funext t
  by_cases h1 : t = rA2
  · subst h1; simp [Function.update_apply, h12.symm, hC2, hC1]
  · by_cases h2 : t = rA1
    · subst h2; simp [Function.update_apply, h12]
    · simp [Function.update_apply, h1, h2]

/-- The condition under which a round records its candidate. -/
def takes (FD CMP : Fin NM) (s : Regs) : Prop :=
  s FD = [] ∧ hd (s rFP) = true ∧ hd (s rFQ) = true ∧ s rC ≠ s CMP

instance (FD CMP : Fin NM) (s : Regs) : Decidable (takes FD CMP s) := by
  unfold takes; infer_instance

theorem run_post {FD RES CMP : Fin NM} (hFD : FD ∉ scr) (hRES : RES ∉ scr) (hCMP : CMP ∉ scr)
    (hFR : FD ≠ RES) (s : Regs) :
    Prog.run (post FD RES CMP) s =
      if takes FD CMP s then Function.update (Function.update (clean s) RES (s rC)) FD [true]
      else clean s := by
  have hEC : rEQF ≠ CMP := fun h => hCMP (by rw [← h]; simp [scr])
  have hEF : rEQF ≠ FD := fun h => hFD (by rw [← h]; simp [scr])
  set s1 := Function.update s rEQF [decide (s rC = s CMP)] with hs1
  have e1 : s1 FD = s FD := Function.update_of_ne hEF.symm _ _
  have e2 : s1 rFP = s rFP := Function.update_of_ne (by decide) _ _
  have e3 : s1 rFQ = s rFQ := Function.update_of_ne (by decide) _ _
  have e4 : s1 rEQF = [decide (s rC = s CMP)] := Function.update_self _ _ _
  have e5 : s1 rC = s rC := Function.update_of_ne (by decide) _ _
  have hcl : ∀ v : Regs, (∀ t, t ∉ scr → v t = s t) →
      (fun t => if t ∈ scr then [] else v t) = clean s := by
    intro v hv; funext t; unfold clean; split_ifs with h
    · rfl
    · exact hv t h
  have hs1o : ∀ t, t ∉ scr → s1 t = s t := fun t ht =>
    Function.update_of_ne (fun h => ht (by rw [h]; simp [scr])) _ _
  rw [post, run_seq, run_seq, run_prim]
  simp only [Prim.apply]
  rw [← hs1, run_ifBlank, e1]
  by_cases h1 : s FD = []
  · rw [if_pos h1, run_ifBit, e2]
    by_cases h2 : hd (s rFP) = true
    · rw [if_pos h2, run_ifBit, e3]
      by_cases h3 : hd (s rFQ) = true
      · rw [if_pos h3, run_ifBit, e4]
        by_cases h4 : s rC = s CMP
        · rw [if_pos (by simp [h4]), run_nop, run_clears, hcl s1 hs1o,
            if_neg (fun h => h.2.2.2 h4)]
        · rw [if_neg (by simp [h4]), if_pos ⟨h1, h2, h3, h4⟩, setRes, run_seq, run_seq, run_prim,
            run_prim, run_prim, run_clears]
          simp only [Prim.apply]
          funext t
          simp only [Function.update_apply]
          by_cases ht : t ∈ scr
          · have hf : t ≠ FD := fun h => hFD (h ▸ ht)
            have hr : t ≠ RES := fun h => hRES (h ▸ ht)
            simp [ht, hf, hr, clean]
          · by_cases hf : t = FD
            · simp [ht, hf, hFR, hFR.symm, hFD]
            · by_cases hr : t = RES
              · simp [ht, hf, hr, e5, hFR, hFR.symm, hRES]
              · simp [ht, hf, hr, clean, hs1o t ht, hFR, hFR.symm]
      · rw [if_neg h3, run_nop, run_clears, hcl s1 hs1o, if_neg (fun h => h3 h.2.2.1)]
    · rw [if_neg h2, run_nop, run_clears, hcl s1 hs1o, if_neg (fun h => h2 h.2.1)]
  · rw [if_neg h1, run_nop, run_clears, hcl s1 hs1o, if_neg (fun h => h1 h.1)]

end Foundations.RSATDF.Gen
