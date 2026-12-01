import Definitions.Def_Foundations_SigmaReplayClosedQueue

/-! Stable compaction of a sparse session-selection bitmap and parallel
fixed-width job records into the global replay queue. -/
set_option maxRecDepth 8192
namespace Foundations.SigmaSessionInitTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP GGMHM SigmaShares
abbrev Row := Bool × List Bool
def selected (xs : List Row) := xs.filterMap fun row => if row.1 then some row.2 else none
def bits (xs : List Row) := xs.map Prod.fst
def data (xs : List Row) := (xs.map Prod.snd).flatten
def zeros (i : Fin 42) (n : ℕ) : Prog 42 := rep i (.prim (.snoc i false)) n
theorem run_zeros (i : Fin 42) (n : ℕ) (s : Store 42) :
    run (zeros i n) s=Function.update s i (s i++List.replicate n false) := by
  induction n generalizing s with
  | zero => simp [zeros,rep]
  | succ n ih =>
    rw [zeros,rep,run_seq,←zeros,ih,run_prim]
    simp [Prim.apply,List.replicate_succ,List.append_assoc]

def step (j : ℕ) : Prog 42 :=
  .ifBit 1 (.prim (.snoc 3 true) ⨾ mvL 4 2 j)
    (.prim (.snoc 5 false) ⨾ zeros 6 j ⨾ dropL 2 j) ⨾ .prim (.tail 1)
def scan (B j : ℕ) := rep 1 (step j) B

def tracks (s : Store 42) (xs : List Row) (j : ℕ) : Prop :=
  s 1=bits xs ∧ s 2=data xs ∧ ∀ r∈xs,r.2.length=j

theorem scanned (xs : List Row) (j : ℕ) (s : Store 42) (h : tracks s xs j) :
    let u := run (scan xs.length j) s
    u 3=s 3++List.replicate (selected xs).length true ∧ u 4=s 4++(selected xs).flatten ∧
    u 5=s 5++List.replicate (xs.length-(selected xs).length) false ∧
    u 6=s 6++List.replicate ((xs.length-(selected xs).length)*j) false ∧
    u 7=s 7 ∧ u 41=s 41 := by
  have small (ys : List Row) : (selected ys).length≤ys.length := List.length_filterMap_le ..
  induction xs generalizing s with
  | nil => simp [scan,rep,selected]
  | cons row xs ih =>
    rcases row with ⟨b,w⟩
    obtain ⟨hf,hd,hw⟩ := h
    have len := hw (b,w) (by simp)
    change w.length=j at len
    have wt : ∀ r∈xs,r.2.length=j := fun r hr => hw r (by simp [hr])
    change s 1=b::bits xs at hf
    change s 2=w++data xs at hd
    let u := run (step j) s
    have take : (s 2).take j=w := by rw [hd,←len,List.take_left]
    have drop : (s 2).drop j=data xs := by rw [hd,←len,List.drop_left]
    have ns : tracks u xs j := by
      refine ⟨?_,?_,wt⟩ <;> cases b <;>
        simp [u,step,run_seq,run_ifBit,run_prim,Prim.apply,run_mvL (by decide : (4:Fin 42)≠2),
          run_dropL,run_zeros,hf,hd,←len,List.drop_left]
    have z := ih u ns
    change let q := run (scan xs.length j) u; _ at z
    obtain ⟨a,b',c,d,e,f⟩ := z
    change let q := run (scan xs.length j) u; _
    dsimp only
    rw [show run (scan ((b,w)::xs).length j) s=run (scan xs.length j) u by rfl,a,b',c,d,e,f]
    have le := small xs
    cases b <;> simp [u,step,run_seq,run_ifBit,run_prim,Prim.apply,run_mvL (by decide : (4:Fin 42)≠2),
      run_dropL,run_zeros,hf,take,selected,List.replicate_succ,List.append_assoc,
      show xs.length+1-(selected xs).length=xs.length-(selected xs).length+1 by omega,
      Nat.add_mul,←List.replicate_add] <;> try congr 1 <;> try omega

    change false :: List.replicate (xs.length-(selected xs).length) false =
      List.replicate (xs.length+1-(selected xs).length) false ∧ j+(xs.length-(selected xs).length)*j=(xs.length+1-(selected xs).length)*j
    rw [show xs.length+1-(selected xs).length=xs.length-(selected xs).length+1 by omega]
    constructor
    · rw [List.replicate_succ]
    · rw [Nat.add_mul];omega

def bound (B j a : ℕ) := B+B*j+B*a
def finish (B j a : ℕ) : Prog 42 :=
  mvL 3 5 B ⨾ mvL 4 6 (B*j) ⨾ zeros 7 (B*a) ⨾ frmL 41 (bound B j a) [3,4,7]
def core (B j a : ℕ) := scan B j ⨾ finish B j a
def inp (xs : List Row) := encodeTuple [bits xs,data xs]
noncomputable def machine (B j a : ℕ) :=
  parseM [1,2] (core B j a) (bound B j a+1) (2*(B+B*j)+2)

theorem flatLen (xs : List Row) (j : ℕ) (hw : ∀ r∈xs,r.2.length=j) :
    (data xs).length=xs.length*j ∧ (selected xs).flatten.length=(selected xs).length*j := by
  induction xs with
  | nil => simp [data,selected]
  | cons r xs ih =>
    obtain ⟨u,v⟩ := ih (fun r hr => hw r (by simp [hr]))
    have z := hw r (by simp)
    cases r with | mk b w =>
      cases b <;> simp_all [data,selected,Nat.succ_mul,Nat.add_mul,Nat.add_comm]

theorem shape (B j a : ℕ) : (core B j a).LoopFree ∧ (core B j a).CoinFree := by
  have lf : (step j).LoopFree := ⟨⟨⟨trivial,lf_mvL ..⟩,⟨trivial,lf_rep _ (P:=.prim (.snoc 6 false)) trivial _,lf_rep _ (P:=.prim (.tail 2)) trivial _⟩⟩,trivial⟩
  have cf : (step j).CoinFree := by
    simp only [step,CoinFree,coinFreeB,Bool.true_and,Bool.and_true,Bool.and_eq_true]
    exact ⟨cf_mvL ..,cf_rep _ (P:=.prim (.snoc 6 false)) rfl _,cf_rep _ (P:=.prim (.tail 2)) rfl _⟩
  refine ⟨⟨lf_rep _ lf _,lf_mvL ..,lf_mvL ..,lf_rep _ (P:=.prim (.snoc 7 false)) trivial _,lf_frmL ..⟩,?_⟩
  exact EtMR.cf_seq2 (cf_rep _ cf _) (EtMR.cf_seq2 (cf_mvL ..) (EtMR.cf_seq2 (cf_mvL ..) (EtMR.cf_seq2 (cf_rep _ (P:=.prim (.snoc 7 false)) rfl _) (cf_frmL ..))))

theorem law (B j a : ℕ) (xs : List Row) (hB : xs.length=B) (hw : ∀ r∈xs,r.2.length=j) :
    (machine B j a).run (inp xs)=PMF.pure (SigmaReplayQueue.pack (SigmaSessionQueue.load B j a (selected xs))) := by
  subst B
  have dl := (flatLen xs j hw).1
  have sl := (flatLen xs j hw).2
  have bl : (bits xs).length=xs.length := by simp [bits]
  have sml : (selected xs).length≤xs.length := List.length_filterMap_le ..
  let s : Store 42 := ld [1,2] [bits xs,data xs]
  let u := run (scan xs.length j) s
  have tr : tracks s xs j := ⟨rfl,rfl,hw⟩
  obtain ⟨h3,h4,h5,h6,h7,h41⟩ := scanned xs j s tr
  change u 3=[]++_ at h3
  change u 4=[]++_ at h4
  change u 5=[]++_ at h5
  change u 6=[]++_ at h6
  change u 7=[] at h7
  change u 41=[] at h41
  simp only [List.nil_append] at h3 h4 h5 h6
  rw [machine,inp,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro w h;simp at h;rcases h with rfl|rfl <;> unfold bound <;> omega)
    (by simp [encodeTuple_cons,encodeTuple_nil,bl,dl];omega)]
  apply congrArg PMF.pure
  change run (finish xs.length j a) u 41=_
  let z := run (zeros 7 (xs.length*a)) (run (mvL 4 6 (xs.length*j)) (run (mvL 3 5 xs.length) u))
  have zm : (xs.length-(selected xs).length)*j ≤ xs.length*j := Nat.mul_le_mul_right _ (Nat.sub_le ..)
  have ht5 : (u 5).take xs.length=u 5 := List.take_of_length_le (by simp [h5])
  have ht6 : (u 6).take (xs.length*j)=u 6 := List.take_of_length_le (by simp [h6,zm])
  have z3 : z 3=List.replicate (selected xs).length true++List.replicate (xs.length-(selected xs).length) false := by
    simp [z,run_zeros,run_mvL (by decide : (3:Fin 42)≠5),run_mvL (by decide : (4:Fin 42)≠6),ht5,h3,h5]
  have z4 : z 4=(selected xs).flatten++List.replicate ((xs.length-(selected xs).length)*j) false := by
    simp [z,run_zeros,run_mvL (by decide : (3:Fin 42)≠5),run_mvL (by decide : (4:Fin 42)≠6),ht6,h4,h6]
  have z7 : z 7=List.replicate (xs.length*a) false := by
    simp [z,run_zeros,run_mvL (by decide : (3:Fin 42)≠5),run_mvL (by decide : (4:Fin 42)≠6),h7]
  have zz : z 41=[] := by simp [z,run_zeros,run_mvL (by decide : (3:Fin 42)≠5),run_mvL (by decide : (4:Fin 42)≠6),h41]
  have lens := Nat.sub_add_cancel sml
  have mul := congrArg (·*j) lens
  rw [Nat.add_mul] at mul
  change run (frmL 41 (bound xs.length j a) [3,4,7]) z 41=_
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [z3,z4,z7,sl,bound] <;> omega)]
  simp [zz,z3,z4,z7,SigmaReplayQueue.pack,SigmaReplayQueue.fields,SigmaSessionQueue.load]

end Foundations.SigmaSessionInitTape
