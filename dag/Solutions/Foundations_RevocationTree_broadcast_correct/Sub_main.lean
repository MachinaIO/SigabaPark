import Definitions.Def_Foundations_RevocationTreeBroadcast

open Foundations Foundations.RevocationTree SigabaNeo

theorem solution (h : ℕ) (f : Leaf h → Bool) (x : Leaf h)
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
