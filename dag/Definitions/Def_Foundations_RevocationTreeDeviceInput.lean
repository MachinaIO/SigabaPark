import Definitions.Def_Foundations_RevocationTreeReceiver
import Definitions.Def_Foundations_RevocationTreeSenderOutput

/-! # Receiver entry point on the transmitted ciphertext
The device's private credential is the path-key array. Its other input is the
unchanged public ciphertext word produced by the broadcast sender. -/
namespace Foundations.RevocationTree.DeviceInput
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GGMHM GlueP

def core (N : ℕ) : Prog 42 := rdL 2 39 N [3,4] ⨾ frmL 41 N [3,1,4]
noncomputable def reorder (N : ℕ) := parseM [1,2] (core N) N N

theorem flags (N : ℕ) : (core N).LoopFree ∧ (core N).CoinFree := by
  have a := cf_rdL (2:Fin 42) 39 N [3,4]
  have b := cf_frmL (41:Fin 42) N [3,1,4]
  simp only [Prog.CoinFree] at *
  simp [core,Prog.LoopFree,Prog.coinFreeB,lf_rdL,lf_frmL, *]

theorem reorder_run (N : ℕ) (r e c : Word)
    (hi : (encodeTuple [r,encodeTuple [e,c]]).length ≤ N) :
    (reorder N).run (encodeTuple [r,encodeTuple [e,c]]) = PMF.pure (encodeTuple [e,r,c]) := by
  have hs := hi
  simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil] at hs
  rw [reorder,run_parseM _ (by unfold Reserved;decide) _ (flags N).1 (flags N).2 _ _
    [r,encodeTuple [e,c]] rfl (by simp [encodeTuple_cons,encodeTuple_nil,length_frame];omega) hi,
    core,run_seq,run_rdL (by decide) N [3,4] [e,c] [] _ rfl (by decide) (by decide)
    (by simp;omega) (by simp [ld,updApp]) (by simp [ld,updApp]),
    run_frmL 41 N [3,1,4] _ (by decide) (by decide) (by simp [ld,updApp,Function.update_apply];omega)]
  simp [ld,updApp,Function.update_apply]

def reorderCost (N : ℕ) := KM*(50*N+30)^2
theorem reorder_cost (N : ℕ) : (reorder N).cost ≤ reorderCost N := by
  apply (cost_parseM_le _ (flags N).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [core,pcount,pcount_frmL,pcount_rdL,List.length_cons,List.length_nil]
  omega

noncomputable def machine (h : ℕ) (f : Leaf h → Bool) (x : Leaf h) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) :=
  let a := path h x
  let N := Device.bound a (cover h f).length h p I J
  (reorder N).andThenLin (Device.machine h f a p q I J)

def costBound (h : ℕ) (f : Leaf h → Bool) (x : Leaf h) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) :=
  let a := path h x
  let n := (cover h f).length
  500000*reorderCost (Device.bound a n h p I J)*Device.costBound h n a p q I J

theorem machine_cost (h : ℕ) (f : Leaf h → Bool) (x : Leaf h) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) :
    (machine h f x p q I J).cost ≤ costBound h f x p q I J :=
  (Machine.cost_andThenLin_le_mul ..).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (reorder_cost _)) (Device.machine_cost ..))

theorem machine_run (h : ℕ) (f : Leaf h → Bool) (x : Leaf h) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) (keys : Word → Word) (hw : ∀ u, (keys u).length = p.keyLen)
    (m : Word) (ct : Ciphertext) (hc : ct ∈ (encrypt h f p q I J keys m).support) :
    (machine h f x p q I J).run
        (encodeTuple [Device.pathKeys keys [] (path h x), SenderOutput.wire ct]) =
      (decrypt (path h x) p q I J keys ct).map Device.output := by
  have hr := Device.pathKeys_length keys p.keyLen hw [] (path h x)
  have haveBody := hc
  obtain ⟨k,_,hs⟩ := (PMF.mem_support_bind_iff ..).mp haveBody
  obtain ⟨hdr,hh,hs'⟩ := (PMF.mem_support_bind_iff ..).mp hs
  obtain ⟨body,hbody,rfl⟩ := (PMF.mem_support_map_iff ..).mp hs'
  have hb := Calls.enc_size q J k m body hbody
  obtain ⟨labels,wrapped⟩ := wrap_support p I keys k _ hdr hh
  have he := Receiver.entries_bound (Receiver.fieldBound h I) hdr (by
    intro z hz
    have hlabel : z.1 ∈ cover h f := labels ▸ List.mem_map_of_mem (f := Prod.fst) hz
    exact ⟨Nat.lt_succ_of_le ((Receiver.cover_depth h f _ hlabel).trans (Nat.le_max_left ..)),
      Nat.lt_succ_of_le ((Calls.enc_size _ _ _ _ _ (wrapped z hz)).trans (Nat.le_max_right ..))⟩)
  have hl : hdr.length = (cover h f).length := by simpa using congrArg List.length labels
  rw [hl] at he
  rw [machine,Machine.run_andThenLin,SenderOutput.wire,reorder_run _ _ _ _ (by
    simp [encodeTuple_cons,encodeTuple_nil,length_frame,Device.bound,hr];omega),PMF.pure_bind]
  exact Device.machine_run h f (path h x) p q I J keys hw m _ hc

end Foundations.RevocationTree.DeviceInput
