import Definitions.Def_Foundations_GaloisIVLookup

/-! Produce the entire ordered primitive-address list from a runtime IV.
Offset zero is the tag mask and positive offsets drive the payload stream. -/
namespace Foundations.GaloisCounterSchedule
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM EtMR SchnorrIDR ElGamalM
open GaloisBlockQueries GaloisVariableCounter GaloisHashedIV GaloisSerializedDigest GaloisConcreteField
abbrev W := List Bool
def one (j : ℕ) : Prog 42 := .prim (.copy 0 20) ⨾ .prim (.clear 41) ⨾ GaloisOffsetTape.program j ⨾ frmN 21 41 128
def loop : List ℕ → Prog 42
  | [] => .prim (.copy 41 21)
  | j::js => one j ⨾ loop js
def steps (L : ℕ) := .prim (.copy 20 0) ⨾ loop (List.range (L+1))
noncomputable def listMachine (L : ℕ) := boundedM (steps L) 128
noncomputable def machine (B L : ℕ) := (GaloisIVScheduleTape.machine B).andThenLin (listMachine L)
theorem raw (j : ℕ) (s : Store 42) (x : Bits) (key : s 20=PRF.funWord x) :
    let y := (one j).run s
    y 20=PRF.funWord x ∧ y 21=s 21++MultiTapeTM.frame (PRF.funWord (offset x j)) := by
  let z := (Prim.clear (41:Fin 42)).apply ((Prim.copy (0:Fin 42) 20).apply s)
  let p := GaloisOffsetTape.program j
  have eval (i : Fin 42) : (p.run z) i =
      (GaloisOffsetTape.program j).run (inputStore 0 (PRF.funWord x)) i ∨ i≠41 := by
    by_cases h : i=41
    · subst i;left
      simp [p,GaloisOffsetTape.program,run_seq,run_prim,run_putW,run_mvL (by decide : (41:Fin 42)≠0),z,Prim.apply,inputStore,key]
    · exact Or.inr h
  have hh := GaloisOffsetTape.run j x
  rw [GaloisOffsetTape.machine,run_boundedM _ (GaloisOffsetTape.shape j).1 (GaloisOffsetTape.shape j).2,
    List.take_of_length_le (by simp [PRF.funWord_length])] at hh
  have e : p.run z 41=PRF.funWord (offset x j) :=
    ((eval 41).resolve_right (by simp)).trans (by simpa using congrArg PMF.support hh)
  have keep (i : Fin 42) (h₁ : i≠0) (h₂ : i≠1) (h₃ : i≠41) : p.run z i=s i := by
    simp [p,GaloisOffsetTape.program,run_seq,run_prim,run_putW,run_mvL (by decide : (41:Fin 42)≠0),z,Prim.apply,h₁,h₂,h₃]
  change (frmN 21 41 128).run (p.run z) 20=_ ∧ (frmN 21 41 128).run (p.run z) 21=_
  rw [run_frmN (by decide : (21:Fin 42)≠41) _ _ (by simp [e,PRF.funWord_length])]
  simp [e,keep,key]
theorem collect (js : List ℕ) (s : Store 42) (x : Bits) (key : s 20=PRF.funWord x) :
    (loop js).run s 41=s 21++encodeTuple (js.map fun j => PRF.funWord (offset x j)) := by
  induction js generalizing s with
  | nil => simp [loop,run_prim,Prim.apply,encodeTuple_nil]
  | cons j js ih =>
    have h := raw j s x key
    rw [loop,run_seq,ih _ h.1,h.2,List.map_cons,encodeTuple_cons,List.append_assoc]
theorem shape (js : List ℕ) : (loop js).LoopFree ∧ (loop js).CoinFree := by
  induction js with
  | nil => exact ⟨trivial,rfl⟩
  | cons j js ih =>
    have b := GaloisOffsetTape.shape j
    exact ⟨⟨⟨trivial,trivial,b.1,lf_frmN ..⟩,ih.1⟩,by simpa [loop,one,CoinFree,coinFreeB] using And.intro (And.intro b.2 (cf_frmN (21:Fin 42) 41 128)) ih.2⟩
theorem phases (L : ℕ) : (steps L).LoopFree ∧ (steps L).CoinFree :=
  ⟨⟨trivial,(shape ..).1⟩,Bool.and_eq_true_iff.mpr ⟨rfl,(shape ..).2⟩⟩
theorem law (B L : ℕ) (key : Bits) (v : NonceBytes) (hv : v.val.length≤B) :
    (machine B L).run (encodeTuple [PRF.funWord key,bytes v.val])=PMF.pure
      (encodeTuple ((List.range (L+1)).map fun j => PRF.funWord (offset (initial (bits.symm key) v) j))) := by
  rw [machine,Machine.run_andThenLin,GaloisIVScheduleTape.compiled B key v hv,PMF.pure_bind,listMachine,
    run_boundedM _ (phases ..).1 (phases ..).2,List.take_of_length_le (by simp [PRF.funWord_length]),steps,run_seq,run_prim,collect _ _ (initial (bits.symm key) v) (by simp [inputStore,Prim.apply])]
  simp [Prim.apply,inputStore]
theorem resource : ∃ K : ℕ,K=500000*(KM*110000^2)*((KM+6*3^42*65*241)*4096^2) ∧
    ∀ B L,(machine B L).cost≤K*(B+1)^4*(L+1)^2 := by
  refine ⟨_,rfl,fun B L => ?_⟩
  have size (js : List ℕ) : (loop js).pcount≤1+2000*js.length := by
    induction js with
    | nil => simp [loop,pcount]
    | cons j js ih => simp only [loop,one,GaloisOffsetTape.program,pcount,pcount_mvL,pcount_putW,pcount_frmN,PRF.funWord_length,List.length_cons];omega
  have g : (listMachine L).cost≤(KM+6*3^42*65*241)*4096^2*(L+1)^2 := by
    apply (cost_boundedM_le _ (phases ..).1 _).trans
    have lim : 128+(steps L).pcount+2≤4096*(L+1) := by
      have h := size (List.range (L+1));simp only [List.length_range] at h;simp [steps,pcount];omega
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim 2)).trans_eq (by ring)
  obtain ⟨K,rfl,f⟩ := GaloisIVLookup.base_cost
  exact (Machine.cost_andThenLin_le_mul ..).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 500000 (f B)) g).trans_eq (by ring))
end Foundations.GaloisCounterSchedule
