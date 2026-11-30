import Definitions.Def_Foundations_GaloisFreshStream
/-! Perfect privacy of nonce-respecting adaptive GCM encryption with a
uniform 128-bit primitive. The entire ciphertext/tag transcript is observed.
Each left/right pair has the same AD and payload byte length. -/
namespace Foundations.GaloisTablePrivacy
open Cslib SigabaNeo Probability.PMF GaloisAdaptiveDomains GaloisCounter GaloisLengths GaloisPolynomial
open GaloisFreshStream GaloisNonceTranscript GaloisConcreteEncoding
structure Challenge where
  nonce : Nonce
  left : Packet
  right : Packet
  ad : left.val.ad=right.val.ad
  size : left.val.ct.length=right.val.ct.length

def choose (b : Bool) (z : Challenge) := if b then z.right else z.left
abbrev Ask := Log R → PMF Challenge
abbrev Table := Nonce → Row

noncomputable def transcript (serve : Nonce → Packet → Input × R) (ask : Ask) (b : Bool) : ℕ → Log R → PMF (Log R)
  | 0,l => PMF.pure l
  | q+1,l => (ask l).bind fun z =>
    if (l.lookup z.nonce).isSome then transcript serve ask b q l
    else transcript serve ask b q ((z.nonce,serve z.nonce (choose b z))::l)

noncomputable def hidden (ask : Ask) : ℕ → Log R → PMF (Log R)
  | 0,l => PMF.pure l
  | q+1,l => (ask l).bind fun z =>
    if (l.lookup z.nonce).isSome then hidden ask q l
    else (uniformAnswer z.left).bind fun u => hidden ask q ((z.nonce,u)::l)

theorem simulate (h : R) (ask : Ask) (b : Bool) (q : ℕ) (l : Log R) (cache : Nonce → Option Row)
    (consistent : ∀ n, (l.lookup n).isSome=(cache n).isSome) :
    (RandomOracle.complete (fun _ : Nonce => uniformOfFintype Row) cache).bind
      (fun f => transcript (fun n p => answer h p (f n)) ask b q l) = hidden ask q l := by
  induction q generalizing l cache with
  | zero => simp [transcript,hidden]
  | succ q ih =>
    simp only [transcript,hidden]
    rw [PMF.bind_comm]
    apply congrArg (PMF.bind _)
    funext z
    cases hl : l.lookup z.nonce with
    | some v => simpa only [hl,Option.isSome_some,ite_true] using ih l cache consistent
    | none =>
      simp only [hl,Option.isSome_none,Bool.false_eq_true,ite_false]
      have hc : cache z.nonce=none := by
        cases e : cache z.nonce with
        | none => rfl
        | some v => have eq := consistent z.nonce; simp [hl,e] at eq
      let next := fun (r : Row) (f : Table) => transcript (fun n p => answer h p (f n)) ask b q
        ((z.nonce,answer h (choose b z) r)::l)
      have eq := congrArg (fun μ : PMF (Row × Table) => μ.bind (fun u => next u.1 u.2))
        (RandomOracle.answer_complete (fun _ : Nonce => uniformOfFintype Row) cache z.nonce)
      simp only [monad_bind_eq_bind,RandomOracle.answer_of_none _ _ _ hc,PMF.bind_map,PMF.bind_bind,
        Function.comp_def] at eq
      change (RandomOracle.complete _ cache).bind (fun f => next (f z.nonce) f) = _
      rw [← eq]
      have mask : (uniformOfFintype Row).map (answer h (choose b z)) = uniformAnswer z.left := by
        rw [fresh]
        cases b
        · rfl
        · exact same _ _ z.ad.symm z.size.symm
      rw [← mask,PMF.bind_map]
      apply congrArg (PMF.bind _)
      funext r
      apply ih
      intro n
      by_cases hn : n=z.nonce
      · simp [hn,List.lookup_cons]
      · simp [List.lookup_cons,Function.update_of_ne hn,beq_eq_false_iff_ne.mpr hn,consistent]

noncomputable def restrict : (Slot → R) ≃ (R × Table) where
  toFun f := (f (.inl ()), fun n => (fun i => f (.inr (.inr (n,i))),f (.inr (.inl n))))
  invFun g := Sum.elim (fun _ => g.1) (Sum.elim (fun n => (g.2 n).2) (fun x => (g.2 x.1).1 x.2))
  left_inv f := by funext s; rcases s with ⟨⟩|(n|⟨n,i⟩) <;> rfl
  right_inv f := rfl

noncomputable def play (b : Bool) (q : ℕ) (ask : Ask) (g : GaloisBlockQueries.Bits → GaloisBlockQueries.Bits) :=
  transcript (fun n p => encrypt block lengthBlock.toEmbedding (GaloisSingleTable.typed g) n p.val) ask b q []

theorem ideal (b : Bool) (q : ℕ) (ask : Ask) :
    (uniformOfFintype (PRF.Funs 128 128)).bind (play b q ask) = hidden ask q [] := by
  have inj : Function.Injective location := fun a b e =>
    Option.some.inj ((left a).symm.trans ((congrArg readSlot e).trans (left b)))
  have law : (uniformOfFintype (Addr → R)).map (fun f => restrict (f ∘ location)) =
      uniformOfFintype (R × Table) := by
    rw [← uniformOfFintype_map_equiv restrict,← uniformOfFintype_map_comp (R:=R) inj,PMF.map_comp]
    rfl
  have eh (f : Addr → R) (n : Nonce) (p : Packet) :
      encrypt block lengthBlock.toEmbedding f n p.val = answer (restrict (f ∘ location)).1 p ((restrict (f ∘ location)).2 n) := by
    simp only [encrypt,auth,payload]
    rfl
  let effect := fun (u : R × Table) => transcript (fun n p => answer u.1 p (u.2 n)) ask b q []
  calc
    _ = ((uniformOfFintype (PRF.Funs 128 128)).map GaloisSingleTable.typed).bind
        (fun f => effect (restrict (f ∘ location))) := by
      rw [PMF.bind_map]
      apply congrArg (PMF.bind _)
      funext g
      simp only [play,eh,effect,Function.comp_def]
    _ = (uniformOfFintype (R × Table)).bind effect := by rw [GaloisSingleTable.random_law,← law,PMF.bind_map];rfl
    _ = _ := by
      rw [← uniformOfFintype_prod R Table,PMF.bind_bind]
      have eq (h : R) : (uniformOfFintype Table).bind (fun f => effect (h,f)) = hidden ask q [] := by
        simpa only [RandomOracle.complete_empty,pi_uniformOfFintype] using simulate h ask b q [] (fun _ => none) (fun _ => rfl)
      simp only [PMF.bind_map,Function.comp_def,eq,PMF.bind_const]

end Foundations.GaloisTablePrivacy
