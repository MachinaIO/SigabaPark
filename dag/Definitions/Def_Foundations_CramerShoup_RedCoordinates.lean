import Definitions.Def_Foundations_CramerShoup_RedDDHInit
import Definitions.Def_Foundations_CramerShoup_RedSeed

/-! # Turning the sampled exponents into public challenge coordinates

The KDF wrapper receives its first challenge coordinate and symmetric key from
the external input. The cipher wrapper samples all three exponents. Both paths
retain the line exponent independently of the public group elements.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
set_option maxRecDepth 8192
variable (C : CramerShoup.Comp)

def generatorInstruction (i : ℕ) : Instruction := ⟨.inr (C.P.elt 0),.inr (C.P.elt 1),.inl i⟩

theorem bounded_generator (i : ℕ) (hi : i ≤ 10) :
    Bounded (fun C _ => (generatorInstruction C i).machine C) := by
  apply Instruction.bounded (fun C => generatorInstruction C i)
  intro C; simp [generatorInstruction,Instruction.light,Select.opWeight]; omega

theorem run_generator (hv : C.P.Valid) (xs : List (List Bool)) (hf : Fits C xs) (hl : xs.length ≤ 61)
    (i a : ℕ) (hi : i < xs.length) (ha : a < C.P.q) (he : xs.getD i [] = ex C a) :
    ((generatorInstruction C i).machine C).run (encodeTuple xs) =
      PMF.pure (encodeTuple (C.P.elt a :: xs)) := by
  have h := width_le_Sz C
  have h0 (j : ℕ) : (C.P.elt j).length < Nb C := by rw [length_elt]; unfold Nb; omega
  have ok : (generatorInstruction C i).Valid C xs :=
    ⟨h0 0,h0 1,hi,residue_elt C hv 0,residue_elt C hv 1,by
      change (xs.getD i []).length ≤ _; rw [he]; simp [ex,length_toBits,W,DHM.DHImpl.W]; omega⟩
  rw [Instruction.run_machine C _ hv xs hf hl ok]
  change PMF.pure (encodeTuple (powerWord C (C.P.elt 0) (C.P.elt 1) (xs.getD i []) :: xs)) = _
  rw [he,powerWord_elt C hv,val_ex C hv ha,Nat.one_mul,Nat.zero_add]

def coordinateInput (r : CramerShoup.Rest) (α γ : ℕ) (v z : List Bool) :=
  [ex C α,ex C γ,v,st C r,z]

def cipherCoordinatesIn : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 10 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 11 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 12 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 13 3 (by decide)).seq <|
  (Move.write 13 4 (by decide)).seq <|
  (Move.write 13 5 (by decide)).seq <|
  (Move.write 13 6 (by decide)).seq <|
  (Move.write 13 7 (by decide)).seq <|
  (Move.write 13 8 (by decide)).seq <|
  (Move.write 13 9 (by decide)).seq <|
  (Move.write 1 10 (by decide)).seq <|
  (Move.write 1 12 (by decide)).seq <|
  (Move.write 1 11 (by decide)).seq <|
  (Move.write 1 13 (by decide)).seq <|
  (Move.write 1 14 (by decide))

def kdfCoordinatesIn : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 1 7 (by decide)).seq <|
  (Move.write 1 8 (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq <|
  (Move.write 1 3 (by decide)).seq <|
  (Move.write 1 6 (by decide))

theorem bounded_cipherCoordinatesIn : Bounded (fun C _ => (cipherCoordinatesIn C).machine C) := by
  apply bounded_route; intro C; simp only [cipherCoordinatesIn,Move.seq,Move.read,Move.write,Route.seq,Route.read,Route.write]; decide
theorem bounded_kdfCoordinatesIn : Bounded (fun C _ => (kdfCoordinatesIn C).machine C) := by
  apply bounded_route; intro C; simp only [kdfCoordinatesIn,Move.seq,Move.read,Move.write,Route.seq,Route.read,Route.write]; decide

theorem run_cipherCoordinatesIn (r : CramerShoup.Rest) (α β γ : ℕ) (hs : r.s.length = C.pH.keyLen) :
    ((cipherCoordinatesIn C).machine C).run (appendExp C (appendExp C (appendExp C (st C r) α) β) γ) =
      PMF.pure (encodeTuple (coordinateInput C r α γ (ex C β) [])) := by
  have sz : C.pH.keyLen + C.P.width + 1 ≤ Sz C := by unfold Sz; omega
  rw [Move.run_machine]
  · simp [cipherCoordinatesIn,coordinateInput,Move.seq,Move.read,Move.write,inputStore,appendExp,st,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc]
  · simp [appendExp,st,encodeTuple_cons,encodeTuple_nil,ex,length_toBits,nn,Nb,W,DHM.DHImpl.W,hs]; omega
  · simp [cipherCoordinatesIn,Move.seq,Move.read,Move.write,inputStore,appendExp,st,encodeTuple_cons,
      encodeTuple_nil,peel_frame,peel_single,List.append_assoc,ex,length_toBits,Nb,W,DHM.DHImpl.W,hs] <;> omega

theorem run_kdfCoordinatesIn (r : CramerShoup.Rest) (α β γ : ℕ) (z : List Bool) (hs : r.s.length = C.pH.keyLen)
    (hz : z.length = C.pK.zLen) :
    ((kdfCoordinatesIn C).machine C).run (appendExp C (appendExp C
      (MultiTapeTM.frame (st C r) ++ encodeTuple [pwK C,C.P.elt β,z]) α) γ) =
      PMF.pure (encodeTuple (coordinateInput C r α γ (C.P.elt β) z)) := by
  have sz : C.pH.keyLen + C.P.width + (pwK C).length + 1 ≤ Sz C := by unfold Sz; omega
  have zl : C.pK.zLen ≤ (pwK C).length := by simp [pwK,KDF.paramsWord,encodeTuple_cons,encodeTuple_nil,unary]; omega
  rw [Move.run_machine]
  · simp [kdfCoordinatesIn,coordinateInput,Move.seq,Move.read,Move.write,inputStore,appendExp,st,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc]
  · simp [appendExp,st,encodeTuple_cons,encodeTuple_nil,ex,length_toBits,nn,Nb,W,DHM.DHImpl.W,hs,hz,length_elt]; omega
  · simp [kdfCoordinatesIn,Move.seq,Move.read,Move.write,inputStore,appendExp,st,encodeTuple_cons,
      encodeTuple_nil,peel_frame,peel_single,List.append_assoc,ex,length_toBits,Nb,W,DHM.DHImpl.W,hs,hz,length_elt] <;> omega

noncomputable def coordinatePowers (localBeta : Bool) :=
  let gamma := (generatorInstruction C 2).machine C
  ((generatorInstruction C 0).machine C).andThenLin
    (if localBeta then gamma.andThenLin ((generatorInstruction C 4).machine C) else gamma)

theorem bounded_coordinatePowers (b : Bool) : Bounded (fun C _ => coordinatePowers C b) := by
  cases b
  · exact Bounded.seq (bounded_generator 0 (by decide)) (bounded_generator 2 (by decide))
  · exact Bounded.seq (bounded_generator 0 (by decide)) (Bounded.seq (bounded_generator 2 (by decide)) (bounded_generator 4 (by decide)))

def coordinateWords (r : CramerShoup.Rest) (α β γ : ℕ) (z : List Bool) (localBeta : Bool) :=
  let base := coordinateInput C r α γ (if localBeta then ex C β else C.P.elt β) z
  if localBeta then C.P.elt β :: C.P.elt γ :: C.P.elt α :: base else C.P.elt γ :: C.P.elt α :: base

theorem run_coordinatePowers (hv : C.P.Valid) (r : CramerShoup.Rest) (α β γ : ℕ)
    (z : List Bool) (localBeta : Bool) (hs : r.s.length = C.pH.keyLen) (ha : α < C.P.q)
    (hg : γ < C.P.q) (hb : localBeta = true → β < C.P.q) (hz : z.length ≤ Sz C) :
    (coordinatePowers C localBeta).run
      (encodeTuple (coordinateInput C r α γ (if localBeta then ex C β else C.P.elt β) z)) =
      PMF.pure (encodeTuple (coordinateWords C r α β γ z localBeta)) := by
  let xs := coordinateInput C r α γ (if localBeta then ex C β else C.P.elt β) z
  have hsz : C.pH.keyLen + C.P.width + 1 ≤ Sz C := by unfold Sz; omega
  have hp : 1 ≤ (pwE C).length := by simp [pwE,PKE.paramsWord,encodeTuple_cons,encodeTuple_nil]; omega
  have hsz' : C.pH.keyLen + C.P.width + 2 ≤ Sz C := by unfold Sz; omega
  have hl : xs.length = 5 := rfl
  have hf : Fits C xs := by
    intro x hx; simp [xs,coordinateInput] at hx
    rcases hx with h|h|h|h|h <;> rw [h] <;> cases localBeta <;>
      simp (config := { failIfUnchanged := false }) [st,encodeTuple_cons,encodeTuple_nil,ex,length_toBits,length_elt,W,DHM.DHImpl.W,hs] <;> omega
  have hwidth (j : ℕ) : (C.P.elt j).length ≤ 16*Sz C := by rw [length_elt]; omega
  have f1 := fits_cons C (hwidth α) hf
  have f2 := fits_cons C (hwidth γ) f1
  have s1 := run_generator C hv xs hf (by omega) 0 α (by omega) ha rfl
  have s2 := run_generator C hv (_::xs) f1 (by simp [hl]) 2 γ (by simp [hl]) hg rfl
  cases localBeta
  · rw [coordinatePowers,Machine.run_andThenLin,s1,PMF.pure_bind]
    exact s2
  · have s3 := run_generator C hv (_::_::xs) f2 (by simp [hl]) 4 β (by simp [hl]) (hb rfl) rfl
    rw [coordinatePowers,Machine.run_andThenLin,s1,PMF.pure_bind,if_pos rfl,
      Machine.run_andThenLin,s2,PMF.pure_bind]
    exact s3

noncomputable def cipherPowerSeed (t : ℕ) := (cipherSeed C t).andThenLin
  (((cipherCoordinatesIn C).machine C).andThenLin (coordinatePowers C true))

noncomputable def kdfPowerSeed (t : ℕ) := (kdfSeed C t).andThenLin
  (((kdfCoordinatesIn C).machine C).andThenLin (coordinatePowers C false))

theorem bounded_cipherPowerSeed : Bounded cipherPowerSeed :=
  Bounded.seq bounded_cipherSeed (Bounded.seq bounded_cipherCoordinatesIn (bounded_coordinatePowers true))

theorem bounded_kdfPowerSeed : Bounded kdfPowerSeed :=
  Bounded.seq bounded_kdfSeed (Bounded.seq bounded_kdfCoordinatesIn (bounded_coordinatePowers false))

theorem run_cipherPowerSeed (hv : C.P.Valid) (t : ℕ) (x : List Bool) :
    let D := NumberKit.expSampler C.P.q t
    (cipherPowerSeed C t).run x = (CramerShoup.restLaw C D).bind fun r =>
      D.bind fun α => D.bind fun β => D.map fun γ => encodeTuple (coordinateWords C r α β γ [] true) := by
  dsimp only
  rw [cipherPowerSeed,Machine.run_andThenLin,run_cipherSeed C hv]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_apply]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro α ha
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro β hb
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro γ hg
  simp only [Function.comp_apply]
  have hs := (rest_bounds C hv t hr).1
  rw [Machine.run_andThenLin,run_cipherCoordinatesIn C _ _ _ _ hs,PMF.pure_bind]
  exact run_coordinatePowers C hv r α β γ [] true hs (DHM.DHImpl.mem_support_expSampler hv.2.1.pos ha)
    (DHM.DHImpl.mem_support_expSampler hv.2.1.pos hg) (fun _ => DHM.DHImpl.mem_support_expSampler hv.2.1.pos hb) (by simp)

theorem run_kdfPowerSeed (hv : C.P.Valid) (t β : ℕ) (z : List Bool) (hz : z.length = C.pK.zLen) :
    let D := NumberKit.expSampler C.P.q t
    (kdfPowerSeed C t).run (encodeTuple [pwK C,C.P.elt β,z]) = (CramerShoup.restLaw C D).bind fun r =>
      D.bind fun α => D.map fun γ => encodeTuple (coordinateWords C r α β γ z false) := by
  dsimp only
  rw [kdfPowerSeed,Machine.run_andThenLin,run_kdfSeed C hv t (encodeTuple [pwK C,C.P.elt β,z]) (kdf_input_fits C β z hz)]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_apply]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro α ha
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro γ hg
  simp only [Function.comp_apply]
  have hs := (rest_bounds C hv t hr).1
  rw [Machine.run_andThenLin,run_kdfCoordinatesIn C _ _ _ _ _ hs hz,PMF.pure_bind]
  have zl : C.pK.zLen ≤ (pwK C).length := by simp [pwK,KDF.paramsWord,encodeTuple_cons,encodeTuple_nil,unary]; omega
  exact run_coordinatePowers C hv r α β γ z false hs (DHM.DHImpl.mem_support_expSampler hv.2.1.pos ha)
    (DHM.DHImpl.mem_support_expSampler hv.2.1.pos hg) (by simp) (by unfold Sz; omega)

end Foundations.CSM
