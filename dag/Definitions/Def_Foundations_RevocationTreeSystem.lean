import Definitions.Def_Foundations_RevocationTreeProvision

/-! # End-to-end broadcast decryption with explicit machines
One setup tape is reused for sender and device provisioning. The sender's
public ciphertext is passed as a bit string to the receiver, together with
the device's private path credential. All costs are sums of trusted machine
time and description length for the four algorithms. -/
namespace Foundations.RevocationTree.System
open SigabaNeo Cslib

def totalKeys (h w : ℕ) (t u : Word) :=
  if u.length ≤ h then Setup.tableKey h w t u else List.replicate w false

theorem key_length (h w : ℕ) (t : Word) (ht : t ∈ ((Setup.tableMachine h w).run []).support) (u : Word) :
    (totalKeys h w t u).length = w := by
  unfold totalKeys
  split
  next hu => exact Setup.key_length h w t u ht hu
  next => simp

theorem ring_congr (h w : ℕ) (t pre a : Word) (hlen : pre.length+a.length ≤ h) :
    Device.pathKeys (totalKeys h w t) pre a = Device.pathKeys (Setup.tableKey h w t) pre a := by
  induction a generalizing pre with
  | nil => simp_all [Device.pathKeys,totalKeys]
  | cons b a ih =>
    have hp : pre.length ≤ h := by simp at hlen;omega
    simp only [Device.pathKeys]
    rw [ih (pre++[b]) (by simp at hlen ⊢;omega)]
    simp [totalKeys,hp]

theorem wrap_congr (p : Cipher.Params) (I : Impl Cipher.sig) (k : Word) (us : List Word)
    (g g' : Word → Word) (hg : ∀ u ∈ us, g u = g' u) :
    wrap p I g k us = wrap p I g' k us := by
  induction us with
  | nil => rfl
  | cons u us ih => simp only [wrap,hg u (.head ..),ih (fun v hv => hg v (.tail _ hv))]

theorem send_total (h : ℕ) (f : Leaf h → Bool) (p q : Cipher.Params) (I J : Impl Cipher.sig)
    (t m : Word) :
    encrypt h f p q I J (Setup.tableKey h p.keyLen t) m = encrypt h f p q I J (totalKeys h p.keyLen t) m := by
  unfold encrypt
  congr 1
  funext k
  rw [wrap_congr p I k (cover h f) (Setup.tableKey h p.keyLen t) (totalKeys h p.keyLen t)
    (fun u hu => by simp [totalKeys,Receiver.cover_depth h f u hu])]

noncomputable def experiment (h : ℕ) (f : Leaf h → Bool) (x : Leaf h) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) (m : Word) : PMF Word :=
  ((Setup.tableMachine h p.keyLen).run []).bind fun t =>
    ((Provision.machine h p.keyLen x).run t).bind fun credential =>
      ((Sender.machine h f (q.msgLens.sup id) p q I J).run (encodeTuple [t,m])).bind fun ct =>
        (DeviceInput.machine h f x p q I J).run (encodeTuple [credential,ct])

theorem correct_law (h : ℕ) (f : Leaf h → Bool) (x : Leaf h)
    (p q : Cipher.Params) (I J : Impl Cipher.sig) (keys : Word → Word)
    (hw : Cipher.Correct p I) (hb : Cipher.Correct q J)
    (hkeys : ∀ u, (keys u).length = p.keyLen) (hlen : q.keyLen ∈ p.msgLens)
    (m : Word) (hm : Cipher.IsMsg q m) (ct : Ciphertext)
    (hc : ct ∈ (encrypt h f p q I J keys m).support) :
    decrypt (path h x) p q I J keys ct = PMF.pure (if f x then none else some m) := by
  obtain ⟨k,hk,hh⟩ := (PMF.mem_support_bind_iff ..).mp hc
  obtain ⟨hdr,hheader,he⟩ := (PMF.mem_support_bind_iff ..).mp hh
  obtain ⟨body,hbody,rfl⟩ := (PMF.mem_support_map_iff ..).mp he
  have kl := Cslib.BitString.length_of_mem_support_uniformList hk
  obtain ⟨labels,wrapped⟩ := wrap_support p I keys k _ hdr hheader
  have ctlen := matching_prefix_count h f x
  rw [← labels, List.filter_map, List.length_map] at ctlen
  let pred := fun z : Word × Word => decide (z.1 <+: path h x)
  change (hdr.filter pred).length = _ at ctlen
  unfold decrypt
  change (match hdr.find? pred with
    | none => PMF.pure none
    | some (u,c) => (Cipher.dec p I (keys u) c).bind fun k' =>
      (Cipher.dec q J k' body).map some) = _
  cases hf : f x <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at ctlen ⊢
  · cases hs : hdr.find? pred with
    | none =>
      have H : hdr.filter pred = [] := by
        apply List.filter_eq_nil_iff.mpr
        simpa using (List.find?_eq_none.mp hs)
      simp [H] at ctlen
    | some z =>
      obtain ⟨u,c⟩ := z
      have hwrap := wrapped (u,c) (List.mem_of_find?_eq_some hs)
      have hkm : Cipher.IsMsg p k := by
        change k.length ∈ p.msgLens
        rwa [kl]
      change ((Cipher.dec p I (keys u) c).bind _) = _
      rw [decrypt_supported p I hw (keys u) k c (hkeys u) hkm hwrap]
      simp [decrypt_supported q J hb k m body kl hm hbody]
  · have hn : hdr.find? pred = none := by
      apply List.find?_eq_none.mpr
      have hempty : hdr.filter pred = [] := List.length_eq_zero_iff.mp ctlen
      simpa using (List.filter_eq_nil_iff.mp hempty)
    rw [hn]

private theorem bind_const {α β : Type} (μ : PMF α) (g : α → PMF β) (v : β)
    (hv : ∀ a ∈ μ.support, g a = PMF.pure v) : μ.bind g = PMF.pure v := by
  rw [Probability.PMF.bind_congr_on_support μ g (fun _ => PMF.pure v) hv, PMF.bind_const]

theorem run_experiment (h : ℕ) (f : Leaf h → Bool) (x : Leaf h) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) (hi : Cipher.Correct p I) (hj : Cipher.Correct q J)
    (hk : q.keyLen ∈ p.msgLens) (m : Word) (hm : Cipher.IsMsg q m) :
    experiment h f x p q I J m = PMF.pure (Device.output (if f x then none else some m)) := by
  unfold experiment
  apply bind_const
  intro t ht
  have ht' := ht
  rw [Setup.tableMachine,Setup.bits_run] at ht'
  have hl := BitString.length_of_mem_support_uniformList ht'
  rw [Provision.machine_run _ _ _ _ hl,PMF.pure_bind,Sender.machine_run _ _ _ _ _ _ _ _ _ hl
    (Finset.le_sup (f := id) hm),PMF.bind_map,send_total]
  apply bind_const
  intro ct hc
  simp only [Function.comp_apply]
  rw [← ring_congr h p.keyLen t [] (path h x) (by simp [Provision.path_length]),
    DeviceInput.machine_run _ _ _ _ _ _ _ _ (key_length h p.keyLen t ht) m _ hc,
    correct_law h f x p q I J _ hi hj (key_length h p.keyLen t ht) hk m hm ct hc,PMF.pure_map]

end Foundations.RevocationTree.System
