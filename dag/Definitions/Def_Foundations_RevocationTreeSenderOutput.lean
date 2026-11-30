import Definitions.Def_Foundations_RevocationTreeBatch

/-! # Framing the completed broadcast ciphertext
The node labels in the public cover are attached to the wrapped keys in order.
Both the header and payload are emitted as self-delimiting fields. -/
namespace Foundations.RevocationTree.SenderOutput
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM

def wire (ct : Ciphertext) := encodeTuple [Receiver.entries ct.1,ct.2]

def entry (u : Word) (N : ℕ) : Prog 42 :=
  rdN 1 0 39 (N+1) ⨾ putW 2 u ⨾ frmL 10 N [2,1]

def collect (N : ℕ) : List Word → Prog 42
  | [] => nop 10
  | u::us => entry u N ⨾ collect N us

theorem collect_flags (N : ℕ) (us : List Word) : (collect N us).LoopFree ∧ (collect N us).CoinFree := by
  induction us with
  | nil => exact ⟨trivial,rfl⟩
  | cons u us ih =>
    have h1 := cf_rdN (1 : Fin 42) 0 39 (N+1)
    have h2 := coinFree_putW (2 : Fin 42) u
    have h3 := cf_frmL (10 : Fin 42) N [2,1]
    obtain ⟨hl,hc⟩ := ih
    simp only [Prog.CoinFree] at *
    simp [collect,entry,Prog.LoopFree,Prog.coinFreeB,lf_rdN,loopFree_putW,lf_frmL, *]

theorem entry_law (N : ℕ) (u c rest : Word) (s : Store 42)
    (hu : u.length ≤ N) (hc : c.length ≤ N) (hi : s 0 = MultiTapeTM.frame c ++ rest)
    (h1 : s 1 = []) (h39 : s 39 = []) :
    let t := run (entry u N) s
    t 0 = rest ∧ t 1 = [] ∧ t 39 = [] ∧ t 10 = s 10 ++ encodeTuple [u,c] ∧
      t 11 = s 11 ∧ t 41 = s 41 := by
  simp only [entry,run_seq,run_rdN (by decide : (1:Fin 42) ≠ 0) (by decide) (by decide) c rest
    (N+1) s hi h39 (by omega),run_putW]
  rw [run_frmL_full 10 N [2,1] _ (by decide) (by decide) (by simpa [h1,Function.update_apply] using And.intro hu hc)]
  simp [clrL,Function.update_apply,h1,h39]

theorem collect_law (N : ℕ) (hdr : Header) (s : Store 42) (hi : s 0 = encodeTuple (hdr.map Prod.snd))
    (h1 : s 1 = []) (h39 : s 39 = []) (hB : ∀ z ∈ hdr, z.1.length ≤ N ∧ z.2.length ≤ N) :
    let t := run (collect N (hdr.map Prod.fst)) s
    t 10 = s 10 ++ Receiver.entries hdr ∧ t 11 = s 11 ∧ t 41 = s 41 := by
  induction hdr generalizing s with
  | nil => simp [collect,Receiver.entries,run_nop]
  | cons z zs ih =>
    obtain ⟨u,c⟩ := z
    obtain ⟨hu,hc⟩ := hB _ (.head ..)
    obtain ⟨r0,r1,r39,r10,r11,r41⟩ := entry_law N u c (encodeTuple (zs.map Prod.snd)) s hu hc
      (by simpa only [List.map_cons,encodeTuple_cons] using hi) h1 h39
    obtain ⟨e10,e11,e41⟩ := ih _ r0 r1 r39 (fun z hz => hB z (.tail _ hz))
    simp [collect,run_seq,Receiver.entries,e10,e11,e41,r10,r11,r41,List.append_assoc]

def prog (N : ℕ) (us : List Word) : Prog 42 :=
  rdN 11 0 39 (N+1) ⨾ collect N us ⨾ frmL 41 N [10,11]
noncomputable def machine (N : ℕ) (us : List Word) := pM (prog N us) N

theorem flags (N : ℕ) (us : List Word) : (prog N us).LoopFree ∧ (prog N us).CoinFree := by
  obtain ⟨hl,hc⟩ := collect_flags N us
  have r := cf_rdN (11 : Fin 42) 0 39 (N+1)
  have f := cf_frmL (41 : Fin 42) N [10,11]
  simp only [Prog.CoinFree] at *
  simp [prog,Prog.LoopFree,Prog.coinFreeB,lf_rdN,lf_frmL, *]

theorem run_machine (N : ℕ) (hdr : Header) (body : Word)
    (hi : (encodeTuple (body::hdr.map Prod.snd)).length ≤ N) (he : (Receiver.entries hdr).length ≤ N)
    (hB : ∀ z ∈ hdr, z.1.length ≤ N ∧ z.2.length ≤ N) :
    (machine N (hdr.map Prod.fst)).run (encodeTuple (body::hdr.map Prod.snd)) = PMF.pure (wire (hdr,body)) := by
  have hb := hi
  rw [encodeTuple_cons,List.length_append,length_frame] at hb
  rw [machine,run_pM _ (flags ..).1 (flags ..).2 _ _ hi,prog,run_seq,
    run_rdN (by decide) (by decide) (by decide) body (encodeTuple (hdr.map Prod.snd)) (N+1) _
      (by simp [inputStore,encodeTuple_cons]) (by simp [inputStore]) (by omega),run_seq]
  let s := Function.update (Function.update (inputStore (0:Fin 42) (encodeTuple (body::hdr.map Prod.snd))) 11 body)
      0 (encodeTuple (hdr.map Prod.snd))
  change PMF.pure (run (frmL 41 N [10,11]) (run (collect N (hdr.map Prod.fst)) s) 41) = _
  obtain ⟨e10,e11,e41⟩ := collect_law N hdr s (by simp [s]) (by simp [s,inputStore])
    (by simp [s,inputStore]) hB
  have t10 : run (collect N (hdr.map Prod.fst)) s 10 = Receiver.entries hdr := e10.trans (by simp [s,inputStore])
  have t11 : run (collect N (hdr.map Prod.fst)) s 11 = body := e11.trans (by simp [s,inputStore])
  have t41 : run (collect N (hdr.map Prod.fst)) s 41 = [] := e41.trans (by simp [s,inputStore])
  rw [run_frmL 41 N [10,11] (run (collect N (hdr.map Prod.fst)) s) (by decide) (by decide)
    (by simp [t10,t11];omega)]
  simp [wire,t10,t11,t41]

theorem collect_count (N h : ℕ) (us : List Word) (hu : ∀ u ∈ us, u.length ≤ h) :
    pcount (collect N us) ≤ us.length*(20*N+h+20)+1 := by
  induction us with
  | nil => simp [collect,nop,pcount]
  | cons u us ih =>
    have := ih (fun v hv => hu v (.tail _ hv))
    have := hu u (.head ..)
    simp only [collect,entry,pcount,pcount_putW,pcount_frmL,pcount_rdN,List.length_cons,List.length_nil]
    rw [Nat.succ_mul us.length];omega

def costBound (N h n : ℕ) := KM*(30*N+n*(20*N+h+20)+40)^2
theorem cost (N h : ℕ) (us : List Word) (hu : ∀ u ∈ us, u.length ≤ h) :
    (machine N us).cost ≤ costBound N h us.length := by
  apply (cost_pM_le _ (flags ..).1 N).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have := collect_count N h us hu
  simp only [prog,pcount,pcount_rdN,pcount_frmL,List.length_cons,List.length_nil]
  omega

end Foundations.RevocationTree.SenderOutput
