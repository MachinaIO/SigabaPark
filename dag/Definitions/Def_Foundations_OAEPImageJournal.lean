import Definitions.Def_Foundations_OAEPChallengeEmbedding
import Definitions.Def_Foundations_OAEPPairExtractor

/-! Native accepted-image challenge service for the independent-image
game. Sampling and updating the replay journal use the same ciphertext.
The journal and the runtime public-key request are framed tape data. -/
namespace Foundations.OAEPImageJournal
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM GGMHM GlueP
open OAEPGuardedGame OAEPImageSampler

def code (n : ℕ) : Prog 42 := .prim (.copy 4 1) ⨾ frmL 3 n [4] ⨾ mvL 3 2 n ⨾ frmL 41 (4*n+4) [1,3]
theorem flags (n : ℕ) : (code n).LoopFree ∧ (code n).CoinFree :=
  ⟨⟨trivial,lf_frmL ..,lf_mvL ..,lf_frmL ..⟩,Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,Bool.and_eq_true_iff.mpr ⟨cf_mvL ..,cf_frmL ..⟩⟩⟩⟩
noncomputable def record (n : ℕ) := parseM [1,2] (code n) (n+1) n

theorem record_law (n : ℕ) (y hist : Word) (cap : (encodeTuple [y,hist]).length≤n) :
    (record n).run (encodeTuple [y,hist]) =
      PMF.pure (encodeTuple [y,MultiTapeTM.frame y++hist]) := by
  have hi := cap;rw [EtMR.len_pair] at hi
  rw [record,run_parseM _ (by unfold Reserved;decide) _ (flags n).1 (flags n).2 _ _ _ rfl
    (by intro a ha;simp at ha;rcases ha with rfl|rfl <;> omega) cap]
  simp only [code,run_seq,run_prim,Prim.apply]
  rw [run_frmL_full 3 n [4] _ (by decide) (by decide) (by simp [ld,updApp];omega)]
  rw [run_mvL (by decide : (3:Fin 42)≠2)]
  rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
    simp [ld,updApp,clrL,encodeTuple_single,length_frame];omega)]
  simp [ld,updApp,clrL,encodeTuple_single,List.take_of_length_le (show hist.length≤n by omega)]

theorem record_cost (n : ℕ) : (record n).cost≤KM*(200*(n+1))^2 := by
  apply (cost_parseM_le _ (flags n).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [code,pcount,pcount_frmL,pcount_mvL];omega

noncomputable def room (D : Trapdoor) (n : ℕ) := 2*((OAEPImageSampler.machine D).time+n)+2
noncomputable def service (D : Trapdoor) (n : ℕ) :=
  (Carry.onFirst (OAEPImageSampler.machine D) n).andThenLin (record (room D n))

theorem law (D : Trapdoor) (n : ℕ) (pk sk : Word) (key : (pk,sk)∈(TDF.keyGen D.t D.impl).support)
    (seen : List Word) (cap : (encodeTuple [packet pk,encodeTuple seen]).length≤n) :
    (service D n).run (encodeTuple [packet pk,encodeTuple seen]) =
      ((TDF.samp D.t D.impl pk).bind (TDF.eval D.t D.impl pk)).map
        (fun y => encodeTuple [y,encodeTuple (y::seen)]) := by
  rw [←OAEPImageSampler.law D pk sk key,service,Machine.run_andThenLin]
  change ((Carry.onFirst _ _).run (MultiTapeTM.frame (packet pk)++encodeTuple [encodeTuple seen])).bind _=_
  rw [Carry.run_onFirst _ n (packet pk) (encodeTuple [encodeTuple seen]) cap,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support;intro y hy
  have hy := ElGamalM.length_le_time_of_mem _ _ _ hy
  have hi := cap;rw [EtMR.len_pair] at hi
  apply record_law
  rw [EtMR.len_pair];unfold room;omega

theorem journal_size (D : Trapdoor) (pk : Word) (seen : List Word)
    (issued : ∀ y∈seen,y∈((OAEPImageSampler.machine D).run (packet pk)).support) :
    (encodeTuple seen).length≤seen.length*(2*(OAEPImageSampler.machine D).time+1) := by
  induction seen with
  | nil => simp [encodeTuple_nil]
  | cons y ys ih =>
    have head := ElGamalM.length_le_time_of_mem _ _ _ (issued y List.mem_cons_self)
    have tail := ih (fun z hz => issued z (List.mem_cons_of_mem _ hz))
    rw [encodeTuple_cons,List.length_append,length_frame,List.length_cons,Nat.succ_mul ys.length]
    omega

theorem clocked_service (D : Trapdoor) (pk sk : Word) (key : (pk,sk)∈(TDF.keyGen D.t D.impl).support)
    (T : ℕ) (seen : List Word) (clock : seen.length≤T)
    (issued : ∀ y∈seen,y∈((OAEPImageSampler.machine D).run (packet pk)).support) :
    let n := 2*((packet pk).length+T*(2*(OAEPImageSampler.machine D).time+1))+2
    (service D n).run (encodeTuple [packet pk,encodeTuple seen]) =
      ((TDF.samp D.t D.impl pk).bind (TDF.eval D.t D.impl pk)).map
        (fun y => encodeTuple [y,encodeTuple (y::seen)]) := by
  apply law D _ pk sk key
  have fit := (journal_size D pk seen issued).trans (Nat.mul_le_mul_right _ clock)
  rw [EtMR.len_pair];omega

open MerkleBounds
theorem uniform : ∃ K d : ℕ,∀ D n,(service D n).cost≤K*(1+n+D.t.secBits+TDF.cost D.impl)^d := by
  let X := fun p : Trapdoor × ℕ => p.2+p.1.t.secBits+TDF.cost p.1.impl
  have n : Poly X (fun p => p.2) := linear (by intro;dsimp [X];omega)
  obtain ⟨K,d,h⟩ := OAEPImageSampler.uniform
  have size : Poly X (fun p => 1+p.1.t.secBits+TDF.cost p.1.impl) :=
    linear (by intro;dsimp [X];omega)
  have im : Poly X (fun p => (OAEPImageSampler.machine p.1).cost) :=
    ((MerkleBounds.const K).mul (size.pow d)).of_le (fun p => h _)
  have time := im.of_le (fun p => Machine.time_le_cost (OAEPImageSampler.machine p.1))
  have hr : Poly X (fun p => room p.1 p.2) :=
    ((MerkleBounds.const 2).mul (time.add n)).add (MerkleBounds.const 2)
  have recCost := ((MerkleBounds.const KM).mul (((MerkleBounds.const 200).mul
    (hr.add (MerkleBounds.const 1))).pow 2)).of_le (fun p => record_cost (room p.1 p.2))
  have carried := ((((MerkleBounds.const 4).mul n).add (MerkleBounds.const 15921400)).mul im).of_le
    (fun p => Carry.cost_onFirst_le (OAEPImageSampler.machine p.1) p.2)
  have total := (((MerkleBounds.const 500000).mul carried).mul recCost).of_le
    (fun p => Machine.cost_andThenLin_le_mul (Carry.onFirst (OAEPImageSampler.machine p.1) p.2) (record (room p.1 p.2)))
  obtain ⟨C,e,he⟩ := total
  exact ⟨C,e,fun D n => by simpa [service,X,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using he (D,n)⟩
end Foundations.OAEPImageJournal
