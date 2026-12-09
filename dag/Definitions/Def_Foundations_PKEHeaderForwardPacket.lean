import Definitions.Def_Foundations_PKEHeaderMachines
import Definitions.Def_Foundations_PKEHeaderBoundedAdmission

/-! A bounded encryption request becomes the ordinary two-field CCA request.
Both candidate messages get the same header. The saved header is available to
the reply handler for recording the ciphertext/header pair. -/
namespace Foundations.PKE.HeaderPacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib ElGamalM GlueP GGMHM AuthenticatedHeader
open SchnorrM.SchnorrImpl (cf_seq)
abbrev Word := List Bool

def body (Q : ℕ) : Prog 42 :=
  .prim (.copy 4 3) ⨾ .prim (.copy 5 3) ⨾ mvL 4 1 Q ⨾ mvL 5 2 Q ⨾
  frmN 41 4 (2*Q) ⨾ frmN 41 5 (2*Q)

theorem flags (Q : ℕ) : (body Q).LoopFree ∧ (body Q).CoinFree :=
  ⟨⟨trivial,trivial,lf_mvL ..,lf_mvL ..,lf_frmN ..,lf_frmN ..⟩,
    cf_seq rfl (cf_seq rfl (cf_seq (cf_mvL ..) (cf_seq (cf_mvL ..) (cf_seq (cf_frmN ..) (cf_frmN ..)))))⟩

theorem law (Q : ℕ) (m v d : Word) (s : Store 42) (h1 : s 1=m) (h2 : s 2=v) (h3 : s 3=d)
    (h41 : s 41=[]) (hm : m.length≤Q) (hv : v.length≤Q) (hd : d.length≤Q) :
    (body Q).run s 41=encodeTuple [pack d m,pack d v] ∧ (body Q).run s 3=d := by
  simp only [body,run_seq,run_prim,Prim.apply]
  rw [run_mvL (i:=4) (j:=1) (by decide),run_mvL (i:=5) (j:=2) (by decide),
    run_frmN (o:=41) (a:=4) (by decide) _ _ (by simp [h1,h2,h3,List.take_of_length_le hm];omega),
    run_frmN (o:=41) (a:=5) (by decide) _ _ (by simp [h1,h2,h3,List.take_of_length_le hv];omega)]
  simp [h1,h2,h3,h41,pack,List.take_of_length_le hm,List.take_of_length_le hv,encodeTuple_cons,encodeTuple_nil]

noncomputable def packet (Q : ℕ) := parseM [1,2,3] (body Q) (Q+1) (6*Q+3)

theorem packet_law (Q : ℕ) (m v d : Word) (hm : m.length≤Q) (hv : v.length≤Q) (hd : d.length≤Q) :
    (packet Q).run (encodeTuple [m,v,d]) = PMF.pure (encodeTuple [pack d m,pack d v]) := by
  rw [packet,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro a (rfl|rfl|rfl) <;> omega)
    (by simp [ElGamalR.length_encodeTuple];omega)]
  exact congrArg PMF.pure (law Q m v d _ (by rfl) (by rfl) (by rfl) (by rfl) hm hv hd).1

theorem packet_cost (Q : ℕ) : (packet Q).cost ≤ KM*(100*(Q+1))^2 := by
  apply (cost_parseM_le _ (flags Q).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [body,pcount,pcount_mvL,pcount_frmN];omega

end Foundations.PKE.HeaderPacket
