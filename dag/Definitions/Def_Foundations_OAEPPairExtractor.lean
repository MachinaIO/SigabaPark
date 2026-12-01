import Definitions.Def_Foundations_OAEPSlotExtraction

/-! # Native two-index extraction from a common ROM transcript snapshot
The two lists are runtime data. First extract a seed from the framed seed
list, then select a paired address and answer from the same snapshot. The
second parser restores the mask address and raw reply to separate frames
before the XOR and wire-order reconstruction. -/
namespace Foundations.OAEPPairExtractor
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ROM
open ROMKDF

def route (flat : Bool) (n : ℕ) : Prog 42 :=
  if flat then frmL 41 n [2] ⨾ mvL 41 1 n else frmL 41 n [2,1]
theorem flags (f : Bool) (n : ℕ) : (route f n).LoopFree ∧ (route f n).CoinFree := by
  cases f
  · exact ⟨lf_frmL ..,cf_frmL ..⟩
  · exact ⟨⟨lf_frmL ..,lf_mvL ..⟩,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_mvL ..⟩⟩
noncomputable def router (f : Bool) (n : ℕ) := parseM [1,2] (route f n) (n+1) n

theorem route_law (f : Bool) (n : ℕ) (x y : Word) (len : (encodeTuple [x,y]).length≤n) :
    (router f n).run (encodeTuple [x,y])=PMF.pure
      (if f then MultiTapeTM.frame y++x else encodeTuple [y,x]) := by
  have h := len;rw [EtMR.len_pair] at h
  rw [router,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by intro a ha;simp at ha;rcases ha with rfl|rfl <;> omega) len]
  cases f
  · rw [show route false n=frmL 41 n [2,1] from rfl,run_frmL _ _ _ _ (by decide) (by decide)
      (by simp [ld,updApp];omega)]
    simp [ld,updApp]
  · simp only [route,ite_true,run_seq,run_mvL (by decide : (41:Fin 42)≠1)]
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by simp [ld,updApp];omega)]
    simp [ld,updApp,clrL,List.take_of_length_le (show x.length≤n by omega),encodeTuple_single]

theorem route_cost (f : Bool) (n : ℕ) : (router f n).cost≤KM*(100*(n+1))^2 := by
  apply (cost_parseM_le _ (flags ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  cases f <;> simp [route,pcount,pcount_frmL,pcount_mvL] <;> omega

noncomputable def pick (n i : ℕ) := Carry.onFirst (SlotTape.machine n i) n
noncomputable def machine (g : Bool) (n i j : ℕ) :=
  (pick n i).andThenLin ((router false n).andThenLin
    ((pick n j).andThenLin ((router true n).andThenLin (OAEPCandidateTape.machine g n))))

private theorem extract (n i : ℕ) (l : List Word) (z : Word) (cap : (encodeTuple [encodeTuple l,z]).length≤n) :
    (pick n i).run (encodeTuple [encodeTuple l,z])=PMF.pure (encodeTuple [l.getD i [],z]) := by
  change (Carry.onFirst _ _).run (MultiTapeTM.frame (encodeTuple l)++encodeTuple [z])=_
  rw [Carry.run_onFirst _ n (encodeTuple l) (encodeTuple [z]) cap,SlotTape.law _ _ _ (by rw [EtMR.len_pair] at cap;omega),PMF.pure_map]
  rfl

private theorem length_member (x : Word) (l : List Word) (mem : x∈l) :
    x.length≤(encodeTuple l).length := by
  induction l with
  | nil => simp at mem
  | cons a as ih =>
    rw [encodeTuple_cons,List.length_append,length_frame]
    rcases List.mem_cons.mp mem with rfl|h
    · omega
    · have := ih h;omega

theorem law (g : Bool) (n i j : ℕ) (seeds rows : List Word) (r s raw : Word)
    (hi : seeds[i]?=some r) (hj : rows[j]?=some (encodeTuple [s,raw]))
    (cap : (encodeTuple [encodeTuple seeds,encodeTuple rows]).length≤n) :
    (machine g n i j).run (encodeTuple [encodeTuple seeds,encodeTuple rows])=
      PMF.pure (OAEPCandidateTape.join g s (OTP.xorWord r raw)) := by
  have hr := length_member _ _ (List.mem_of_getElem? hi)
  have he := length_member _ _ (List.mem_of_getElem? hj)
  have ri : seeds.getD i []=r := by simp [List.getD_eq_getElem?_getD,hi]
  have rj : rows.getD j []=encodeTuple [s,raw] := by simp [List.getD_eq_getElem?_getD,hj]
  have h := cap;rw [EtMR.len_pair] at h
  have l₁ : (encodeTuple [r,encodeTuple rows]).length≤n := by rw [EtMR.len_pair];omega
  have l₂ : (encodeTuple [encodeTuple rows,r]).length≤n := by rw [EtMR.len_pair];omega
  have l₃ : (encodeTuple [encodeTuple [s,raw],r]).length≤n := by rw [EtMR.len_pair];omega
  have l₄ : (encodeTuple [r,s,raw]).length≤n := by rw [EtMR.len_pair] at he;rw [PRFMAC.length_three];omega
  rw [machine,Machine.run_andThenLin,extract _ _ _ _ cap,ri,PMF.pure_bind,
    Machine.run_andThenLin,route_law false _ _ _ l₁,if_neg (by decide : ¬ false=true),PMF.pure_bind,
    Machine.run_andThenLin,extract _ _ _ _ l₂,rj,PMF.pure_bind,
    Machine.run_andThenLin,route_law true _ _ _ l₃,if_pos rfl,PMF.pure_bind]
  exact OAEPCandidateTape.run_machine g n r s raw l₄

open MerkleBounds
set_option maxHeartbeats 1500000 in
theorem uniform : ∃ K d : ℕ,∀ (g : Bool) (n i j : ℕ),
    (machine g n i j).cost≤K*(1+n+i+j)^d := by
  let X := fun a : Bool × ℕ × ℕ × ℕ => a.2.1+a.2.2.1+a.2.2.2
  have hn : Poly X (fun a => a.2.1) := linear (by intro;dsimp [X];omega)
  have hi : Poly X (fun a => a.2.2.1) := linear (by intro;dsimp [X];omega)
  have hj : Poly X (fun a => a.2.2.2) := linear (by intro;dsimp [X];omega)
  have sel (k : Bool × ℕ × ℕ × ℕ → ℕ) (hk : Poly X k) :
      Poly X (fun a => (pick a.2.1 (k a)).cost) := by
    apply Poly.of_le _ (fun a => (Carry.cost_onFirst_le ..).trans
      (Nat.mul_le_mul_left _ (SlotTape.cost a.2.1 (k a))))
    unfold Carry.onFirstFactor
    exact ((((MerkleBounds.const 4).mul hn).add (MerkleBounds.const 15921400)).mul
      ((MerkleBounds.const KM).mul (((hn.add ((hk.add (MerkleBounds.const 1)).mul
        (((MerkleBounds.const 8).mul hn).add (MerkleBounds.const 14)))).add (MerkleBounds.const 1)).pow 2)))
  have ro (b : Bool) : Poly X (fun a => (router b a.2.1).cost) := by
    apply Poly.of_le _ (fun a : Bool × ℕ × ℕ × ℕ => route_cost b a.2.1)
    exact (MerkleBounds.const KM).mul (((MerkleBounds.const 100).mul (hn.add (MerkleBounds.const 1))).pow 2)
  obtain ⟨C,e,hc⟩ := OAEPCandidateTape.uniform
  have cand : Poly X (fun a => (OAEPCandidateTape.machine a.1 a.2.1).cost) :=
    ((MerkleBounds.const C).mul ((hn.add (MerkleBounds.const 1)).pow e)).of_le (fun a => hc ..)
  have chain (F G : Bool × ℕ × ℕ × ℕ → Machine) (hf : Poly X (fun a => (F a).cost))
      (hg : Poly X (fun a => (G a).cost)) : Poly X (fun a => ((F a).andThenLin (G a)).cost) :=
    (((MerkleBounds.const 500000).mul hf).mul hg).of_le (fun a => Machine.cost_andThenLin_le_mul ..)
  have total := chain _ _ (sel _ hi) (chain _ _ (ro false) (chain _ _ (sel _ hj) (chain _ _ (ro true) cand)))
  obtain ⟨K,d,bound⟩ := total
  exact ⟨K,d,fun g n i j => by simpa [machine,X,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound (g,n,i,j)⟩

end Foundations.OAEPPairExtractor
