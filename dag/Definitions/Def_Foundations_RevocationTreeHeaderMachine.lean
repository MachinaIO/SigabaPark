import Definitions.Def_Foundations_RevocationTreeBroadcast
import Definitions.Def_Foundations_GlueP_Bounded

/-!
# Broadcast receiver header selection on tapes
Boneh–Shoup §5.6, (5.35). An address is public and specializes the receiver
program. On a header encoded as alternating framed node addresses and wrapped
keys, it emits the first matching framed pair, or the empty word on a miss.
The empty address is a valid root label and is distinguished from a miss.
-/

namespace Foundations.RevocationTree.Receiver

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM Cslib Turing

def entries : Header → Word
  | [] => []
  | (u,c) :: rest => encodeTuple [u,c] ++ entries rest

def answer : Option (Word × Word) → Word
  | none => []
  | some (u,c) => encodeTuple [u,c]

def yes : Prog 42 := putW 4 [true]
def no : Prog 42 := .prim (.clear 4)

/-- Tape 3 holds a candidate prefix. Tape 4 receives the result. -/
def checkP : Word → Prog 42
  | [] => .ifBlank 3 yes no
  | b :: bs =>
    let more := .prim (.tail 3) ⨾ checkP bs
    .ifBlank 3 yes (if b then .ifBit 3 more no else .ifBit 3 no more)

theorem flags (a : Word) : (checkP a).LoopFree ∧ (checkP a).CoinFree := by
  induction a with
  | nil => exact ⟨⟨loopFree_putW _ _,trivial⟩,rfl⟩
  | cons b bs ih =>
    obtain ⟨hl,hc⟩ := ih
    cases b <;> simp_all [checkP, Prog.LoopFree, Prog.CoinFree, Prog.coinFreeB, yes, no, putW]

theorem count_check (a : Word) : pcount (checkP a) ≤ 7 * a.length + 5 := by
  induction a with
  | nil => decide
  | cons b bs ih => cases b <;> simp [checkP, pcount, yes, no, pcount_putW] <;> omega

theorem check_spec (a : Word) (s : Store 42) :
    (run (checkP a) s 4 = if s 3 <+: a then [true] else []) ∧
    (∀ j : Fin 42, j ≠ 3 → j ≠ 4 → run (checkP a) s j = s j) := by
  induction a generalizing s with
  | nil =>
    by_cases h : s 3 = [] <;>
      simp [checkP, run_ifBlank, h, yes, no, run_putW, run_prim, Prim.apply, Function.update_apply] <;> grind
  | cons b bs ih =>
    cases he : s 3 with
    | nil => simp [checkP, run_ifBlank, he, yes, run_putW, Function.update_apply] <;> grind
    | cons c cs =>
      have next := ih (Function.update s 3 cs)
      cases b <;> cases c <;>
        simp_all [checkP, run_ifBlank, run_ifBit, run_seq, run_prim, Prim.apply,
          no, hd, Function.update_apply] <;> grind

def readPair (B : ℕ) : Prog 42 :=
  .prim (.clear 1) ⨾ .prim (.clear 2) ⨾ rdL 0 39 B [1,2]

theorem read_pair_run (B : ℕ) (u c rest : Word) (s : Store 42)
    (h : s 0 = encodeTuple [u,c] ++ rest) (hd : s 39 = []) (hu : u.length < B)
    (hc : c.length < B) :
    run (readPair B) s =
      Function.update (Function.update (Function.update s 1 u) 2 c) 0 rest := by
  simp only [readPair, run_seq, run_prim, Prim.apply]
  rw [run_rdL (by decide) B [1,2] [u,c] rest _ rfl (by decide) (by decide)
    (by simpa using And.intro hu hc) (by simpa using h) (by simpa using hd)]
  funext j
  by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;> by_cases h0 : j = 0 <;>
    simp_all [updApp, Function.update_apply]

def scan (a : Word) (B : ℕ) : ℕ → Prog 42
  | 0 => noOutput
  | n+1 => .ifBlank 0 noOutput
      (readPair B ⨾ .prim (.copy 3 1) ⨾ checkP a ⨾
       .ifBit 4 (frmL 41 B [1,2]) (scan a B n))
where noOutput : Prog 42 := .prim (.clear 41)

theorem scan_flags (a : Word) (B n : ℕ) : (scan a B n).LoopFree ∧ (scan a B n).CoinFree := by
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    obtain ⟨hl,hc⟩ := ih
    obtain ⟨tl,tc⟩ := flags a
    have rc := cf_rdL (0 : Fin 42) 39 B [1,2]
    have fc := cf_frmL (41 : Fin 42) B [1,2]
    simp_all [scan, scan.noOutput, readPair, Prog.LoopFree, Prog.CoinFree, Prog.coinFreeB,
      lf_rdL, lf_frmL]

theorem scan_count (a : Word) (B n : ℕ) :
    pcount (scan a B n) ≤ n * (26*B + 7*a.length + 24) + 1 := by
  induction n with
  | zero => simp [scan,scan.noOutput,pcount]
  | succ n ih =>
    have hc := count_check a
    simp only [scan, scan.noOutput, readPair, pcount, pcount_frmL, pcount_rdL,
      List.length_cons, List.length_nil]
    rw [Nat.succ_mul n]
    omega

theorem scan_run (a : Word) (B n : ℕ) (hdr : Header) (s : Store 42)
    (hn : hdr.length ≤ n) (h0 : s 0 = entries hdr) (h39 : s 39 = []) (h41 : s 41 = [])
    (hw : ∀ z ∈ hdr, z.1.length < B ∧ z.2.length < B) :
    run (scan a B n) s 41 = answer (hdr.find? fun z => decide (z.1 <+: a)) := by
  induction n generalizing hdr s with
  | zero =>
    have : hdr = [] := List.length_eq_zero_iff.mp (by omega)
    subst hdr
    rfl
  | succ n ih =>
    cases hdr with
    | nil => simp [scan, scan.noOutput, run_ifBlank, h0, entries, answer, run_prim, Prim.apply]
    | cons z zs =>
      obtain ⟨u,c⟩ := z
      obtain ⟨hu,hc⟩ := hw _ (.head ..)
      have nz : s 0 ≠ [] := by
        rw [h0, entries, encodeTuple_cons]
        cases u <;> simp [frame_nil, frame_cons, List.append_assoc]
      simp only [scan,run_ifBlank,if_neg nz,run_seq, read_pair_run B u c (entries zs) s h0 h39 hu hc,
        run_prim, Prim.apply]
      let st := Function.update (Function.update (Function.update (Function.update s 1 u) 2 c) 0
        (entries zs)) 3 u
      change run (.ifBit 4 (frmL 41 B [1,2]) (scan a B n)) (run (checkP a) st) 41 = _
      obtain ⟨flag,keep⟩ := check_spec a st
      have state3 : st 3 = u := by simp [st]
      rw [state3] at flag
      have keep' (j : Fin 42) (h3 : j ≠ 3) (h4 : j ≠ 4) := keep j h3 h4
      have s1 : run (checkP a) st 1 = u := by rw [keep' 1 (by decide) (by decide)]; simp [st]
      have s2 : run (checkP a) st 2 = c := by rw [keep' 2 (by decide) (by decide)]; simp [st]
      have out : run (checkP a) st 41 = [] := by rw [keep' 41 (by decide) (by decide)]; simpa [st]
      by_cases hp : u <+: a
      · simp only [run_ifBit, flag, if_pos hp, hd, List.headD_cons, if_true]
        rw [run_frmL 41 B [1,2] (run (checkP a) st) (by decide) (by decide) (by simpa [s1,s2] using And.intro hu.le hc.le)]
        simp [out,s1,s2,List.find?_cons,hp,answer]
      · simp only [run_ifBit,flag,if_neg hp,hd,List.headD_nil,Bool.false_eq_true,if_false]
        rw [ih zs _ (by simpa using hn) (by rw [keep' 0 (by decide) (by decide)]; simp [st])
          (by rw [keep' 39 (by decide) (by decide)]; simpa [st]) out
          (fun z hz => hw z (.tail _ hz))]
        simp [List.find?_cons,hp]

/-- Size of an input containing at most n entries and fields shorter than B. -/
def inputBound (B n : ℕ) := n * (4*B+2)

theorem entries_bound (B : ℕ) (hdr : Header)
    (hw : ∀ z ∈ hdr, z.1.length < B ∧ z.2.length < B) :
    (entries hdr).length ≤ inputBound B hdr.length := by
  induction hdr with
  | nil => simp [entries,inputBound]
  | cons z zs ih =>
    obtain ⟨u,c⟩ := z
    obtain ⟨hu,hc⟩ := hw _ (.head ..)
    change u.length < B at hu
    change c.length < B at hc
    have hi := ih (fun z hz => hw z (.tail _ hz))
    simp only [inputBound] at hi ⊢
    simp only [entries,List.length_append,encodeTuple_cons,encodeTuple_nil,List.length_nil,
      length_frame,List.length_cons,Nat.succ_mul zs.length]
    omega

noncomputable def machine (a : Word) (B n : ℕ) : Machine :=
  boundedM (scan a B n) (inputBound B n)

def costBound (h B n : ℕ) : ℕ :=
  (KM + 6*3^42*65*241) * (inputBound B n + n*(26*B+7*h+24) + 3)^2

theorem machine_cost (a : Word) (B n : ℕ) : (machine a B n).cost ≤ costBound a.length B n := by
  apply (cost_boundedM_le _ (scan_flags a B n).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have hc := scan_count a B n
  omega

theorem machine_run (a : Word) (B n : ℕ) (hdr : Header) (hn : hdr.length ≤ n)
    (hw : ∀ z ∈ hdr, z.1.length < B ∧ z.2.length < B) :
    (machine a B n).run (entries hdr) =
      PMF.pure (answer (hdr.find? fun z => decide (z.1 <+: a))) := by
  have hi := (entries_bound B hdr hw).trans (Nat.mul_le_mul_right (4*B+2) hn)
  rw [machine,run_boundedM _ (scan_flags a B n).1 (scan_flags a B n).2,
    List.take_of_length_le (by exact Nat.le_succ_of_le hi)]
  rw [scan_run a B n hdr _ hn (by simp [inputStore]) (by simp [inputStore]) (by simp [inputStore]) hw]

theorem cover_depth (h : ℕ) (f : Leaf h → Bool) (u : Word) (hu : u ∈ cover h f) :
    u.length ≤ h := by
  induction h generalizing u with
  | zero => cases hv : f () <;> simp [cover,hv] at hu <;> simp [hu]
  | succ h ih =>
    simp only [cover] at hu
    split at hu
    · simpa using (show u = [] by simpa using hu) ▸ (Nat.zero_le (h+1))
    · rcases List.mem_append.mp hu with hl | hr
      all_goals
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (by assumption)
        exact Nat.succ_le_succ (ih _ _ hv)

def fieldBound (h : ℕ) (I : Impl Cipher.sig) : ℕ := max h (I.machine Cipher.Alg.enc).time + 1

theorem from_encrypt (h : ℕ) (f : Leaf h → Bool) (a : Word) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) (keys : Word → Word) (m : Word) (ct : Ciphertext)
    (hc : ct ∈ (encrypt h f p q I J keys m).support) :
    (machine a (fieldBound h I) (cover h f).length).run (entries ct.1) =
      PMF.pure (answer (ct.1.find? fun z => decide (z.1 <+: a))) := by
  obtain ⟨k,_,hrest⟩ := (PMF.mem_support_bind_iff ..).mp hc
  obtain ⟨hdr,hh,hct⟩ := (PMF.mem_support_bind_iff ..).mp hrest
  obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hct
  obtain ⟨labels,wrapped⟩ := wrap_support p I keys k _ hdr hh
  apply machine_run
  · simpa using (congrArg List.length labels).le
  · intro z hz
    have hu : z.1 ∈ cover h f := labels ▸ List.mem_map_of_mem (f := Prod.fst) hz
    have hd := cover_depth h f _ hu
    have hw := wrapped z hz
    obtain ⟨xs,hxs,rfl'⟩ := (PMF.mem_support_map_iff ..).mp hw
    obtain ⟨raw,hraw,hout⟩ := (PMF.mem_support_map_iff ..).mp hxs
    have e : StreamCipher.dec1 raw = z.2 := by
      subst xs
      exact rfl'
    have hl := (ElGamalM.length_dec1_le raw).trans (ElGamalM.length_le_time_of_mem _ _ _ hraw)
    rw [e] at hl
    exact ⟨Nat.lt_succ_of_le (hd.trans (Nat.le_max_left ..)),
      Nat.lt_succ_of_le (hl.trans (Nat.le_max_right ..))⟩

end Foundations.RevocationTree.Receiver
