import Definitions.Def_Foundations_Signature

/-! # Online/offline signatures and streamed authentication

Boneh–Shoup §14.5, pp. 595–596. An offline token consists of a fresh one-time
key pair and the long-term signature on its public key. The online step
accesses only this token. In the stream variant each packet authenticates the
next verification key, beginning with the fixed long-term verification key. -/
namespace Foundations.CertifiedStream
open SigabaNeo Cslib
abbrev W := List Bool

noncomputable def offline (p p₁ : Signature.Params) (long one : Impl Signature.sig) (sk : W) :=
  (Signature.keyGen p₁ one).bind fun keys =>
    (Signature.sign p long sk keys.1).map fun cert => (keys,cert)

noncomputable def online (p₁ : Signature.Params) (one : Impl Signature.sig) (token : (W × W) × W) (m : W) :=
  (Signature.sign p₁ one token.1.2 m).map fun sig => (token.1.1,token.2,sig)

noncomputable def verify (p p₁ : Signature.Params) (long one : Impl Signature.sig)
    (pk m : W) (out : W × W × W) :=
  (Signature.verify p long pk out.1 out.2.1).bind fun b =>
    if b = [true] then Signature.verify p₁ one out.1 m out.2.2 else PMF.pure [false]

/-- Honest offline certification and online signing compose for every supported
token. The two validity premises are the base schemes' checks on their
respective signed messages. -/
theorem honest (p p₁ : Signature.Params) (long one : Impl Signature.sig) (pk sk m : W)
    (h₀ : ∀ k ∈ (Signature.keyGen p₁ one).support, ∀ c ∈ (Signature.sign p long sk k.1).support,
      Signature.verify p long pk k.1 c = PMF.pure [true])
    (h₁ : ∀ k ∈ (Signature.keyGen p₁ one).support, ∀ s ∈ (Signature.sign p₁ one k.2 m).support,
      Signature.verify p₁ one k.1 m s = PMF.pure [true]) :
    ∀ t ∈ (offline p p₁ long one sk).support, ∀ o ∈ (online p₁ one t m).support,
      verify p p₁ long one pk m o = PMF.pure [true] := by
  intro t ht o ho
  obtain ⟨k,hk,hc⟩ := (PMF.mem_support_bind_iff ..).mp ht
  obtain ⟨c,hcert,rfl⟩ := (PMF.mem_support_map_iff ..).mp hc
  obtain ⟨s,hs,rfl⟩ := (PMF.mem_support_map_iff ..).mp ho
  simp [verify,h₀ k hk c hcert,h₁ k hk s hs]

theorem offline_split (issued : List (W × W)) (pk m : W) (hnew : ∀ x ∈ issued, x.2 ≠ m) :
    pk ∉ issued.map Prod.fst ∨ ∃ old, (pk,old) ∈ issued ∧ old ≠ m := by
  classical
  by_cases h : pk ∈ issued.map Prod.fst
  · obtain ⟨⟨k,old⟩,hm,rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨old,hm,hnew _ hm⟩
  · exact Or.inl h

abbrev Packet := W × W × W

def signedWord (m next : W) := encodeTuple [m,next]

def accepts (V : W → W → W → Prop) : W → List Packet → Prop
  | _, [] => True
  | pk, (m,next,sig)::rest => V pk (signedWord m next) sig ∧ accepts V next rest

def send (S : W → W → W) : W → List (W × W × W) → List Packet
  | _, [] => []
  | sk, (m,pk',sk')::rest => (m,pk',S sk (signedWord m pk'))::send S sk' rest

/-- At any round the signing/verification pair belongs to the same ephemeral
key. The first invocation can instead use the long-term pair. -/
theorem honest_send (S : W → W → W) (V : W → W → W → Prop) (valid : W → W → Prop)
    (correct : ∀ pk sk, valid pk sk → ∀ w, V pk w (S sk w)) :
    ∀ pk sk (rows : List (W × W × W)), valid pk sk →
      (∀ row ∈ rows, valid row.2.1 row.2.2) → accepts V pk (send S sk rows)
  | _,_,[],_,_ => trivial
  | pk,sk,(m,pk',sk')::rows,hs,hr => ⟨correct pk sk hs _,honest_send S V valid correct pk' sk' rows
        (hr (m,pk',sk') (by simp)) (fun x hx => hr x (by simp [hx]))⟩

def lastKey : W → List Packet → W
  | pk, [] => pk
  | _, p::rest => lastKey p.2.1 rest

/-- The first altered payload or successor key in a verified stream yields
a valid signature on different data under the original key at that slot. -/
theorem first_change (V : W → W → W → Prop) : ∀ (pk : W) (real forged : List Packet),
    real.length = forged.length → accepts V pk forged →
    real.map (fun p => (p.1,p.2.1)) ≠ forged.map (fun p => (p.1,p.2.1)) →
    ∃ pre : List Packet, ∃ old new : Packet, ∃ a b : List Packet,
      forged = pre ++ new::b ∧ (∃ rp : List Packet, real = rp ++ old::a ∧
        rp.map (fun p => (p.1,p.2.1)) = pre.map (fun p => (p.1,p.2.1))) ∧
      signedWord old.1 old.2.1 ≠ signedWord new.1 new.2.1 ∧
      V (lastKey pk pre) (signedWord new.1 new.2.1) new.2.2
  | _, [], [], _, _, hn => False.elim (hn rfl)
  | _, [], _::_, hl, _, _ => by simp at hl
  | _, _::_, [], hl, _, _ => by simp at hl
  | pk, old::rs, new::fs, hl, hv, hn => by
    classical
    by_cases he : (old.1,old.2.1) = (new.1,new.2.1)
    · have hk := congrArg Prod.snd he
      have hne : rs.map (fun p => (p.1,p.2.1)) ≠ fs.map (fun p => (p.1,p.2.1)) :=
        fun eq => hn (by simp [he,eq])
      obtain ⟨pre,o,n,a,b,hf,⟨rp,hr,hp⟩,hword,hver⟩ :=
        first_change V new.2.1 rs fs (by simpa using hl) hv.2 hne
      refine ⟨new::pre,o,n,a,b,by simp [hf],⟨old::rp,by simp [hr],by simp [he,hp]⟩,hword,?_⟩
      exact hver
    · refine ⟨[],old,new,rs,fs,rfl,⟨[],rfl,rfl⟩,?_,hv.1⟩
      intro h
      have e := encodeTuple_injective h
      change [old.1,old.2.1] = [new.1,new.2.1] at e
      exact he (by simpa using e)

end Foundations.CertifiedStream
