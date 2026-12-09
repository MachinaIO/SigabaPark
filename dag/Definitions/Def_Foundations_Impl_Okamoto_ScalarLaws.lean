import Definitions.Def_Foundations_Impl_Okamoto_Scalar
import Definitions.Def_Foundations_Impl_Okamoto_Verify

/-! # Framed input and output laws of Okamoto response and extraction -/
namespace Foundations.Okamoto.Scalar
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open DLog SchnorrM SchnorrM.SchnorrImpl DHM ElGamalM ElGamalM.ElG NumberKit
open Sim (paramWord prefixLen)
variable (P : ZpParams) (p : SigmaProtocol.Params)

def pair (a b : ZMod P.q) := encodeTuple [Schnorr.sc P a.val,Schnorr.sc P b.val]
theorem pair_len (a b : ZMod P.q) : (pair P a b).length = Commit.pairLen P := by
  simp [pair,Prog.encodeTuple_cons,Prog.encodeTuple_nil,length_sc,Commit.pairLen]; omega

theorem run_pair (i j r : Fin 42) (hi : i ≠ r) (hj : j ≠ r) (hij : i ≠ j) (s : Store 42)
    (a b : ZMod P.q) (h : s r = pair P a b) :
    run (readPair P r i j) s = Function.update (Function.update (Function.update s r [])
      i (s i ++ Schnorr.sc P a.val ++ pad P (Sw P))) j (s j ++ Schnorr.sc P b.val ++ pad P (Sw P)) := by
  simp only [readPair,run_seq]
  rw [← length_sc (P := P) a.val,run_unframeN hi (Schnorr.sc P a.val) (encodeTuple [Schnorr.sc P b.val]) _ (h.trans (frame_append _ _)),run_emitW]
  rw [length_sc,← length_sc (P := P) b.val,run_unframeN hj (Schnorr.sc P b.val) [] _ (by simp [run_emitW,hi.symm,Prog.encodeTuple_cons,Prog.encodeTuple_nil]),run_emitW]
  funext k
  by_cases hk : k = i <;> by_cases hk' : k = j <;> by_cases hkr : k = r <;>
    simp_all [Function.update_apply,length_sc]

theorem run_post (hv : P.Valid) (s : Store 42) (a b : ZMod P.q) (ha : s 17 = qw P a)
    (hb : s 12 = qw P b) (h1 : s 1 = []) :
    run (post P) s 1 = encodeTuple [pair P a b] := by
  simp only [post,run_seq,run_prim,Prim.apply]
  rw [run_outG (a := 17) (by decide) _ _ (by have := Sw_lt_W hv; simp [ha,qw]; omega)]
  rw [run_outG (a := 12) (by decide) _ _ (by have := Sw_lt_W hv; simp [hb,qw]; omega)]
  rw [run_outG (a := 18) (by decide) _ _ (by simp [ha,hb,qw,take_Sw hv,Commit.pairLen]; omega)]
  simp [ha,hb,h1,qw,take_Sw hv,sc_eq,Prog.encodeTuple_cons,Prog.encodeTuple_nil,pair]
  rw [List.take_of_length_le (by simp [Commit.pairLen]; omega)]

theorem out_Resp (hv : P.Valid) (hq : 2^p.chalLen ≤ P.q) (H Y : List Bool) (hY : Y.length = P.width)
    (a b u v : ZMod P.q) (c : List Bool) (hc : SigmaProtocol.IsChal p c) :
    (machineResp P p H).run (encodeTuple [paramWord P p H, pair P a b, Y, pair P u v, c]) =
      PMF.pure (encodeTuple [pair P (u+a*LinearSigma.challenge P.q c) (v+b*LinearSigma.challenge P.q c)]) := by
  haveI := Schnorr.fact_q hv
  have hc' : c.length = p.chalLen := hc
  rw [machineResp,run_machB (shapeResp P p H),BitString.uniformList_zero,PMF.pure_map,
    List.take_of_length_le (by simp [cap,prefixLen,Prog.encodeTuple_cons,Prog.encodeTuple_nil,hY,pair_len,hc']; omega)]
  let input := encodeTuple [paramWord P p H, pair P a b, Y, pair P u v, c]
  let S := run (setupResp P p H) (Function.update (inputStore 0 input) 2 [])
  have hI := init_setupC P input []
  have facts : Blank19 S ∧ Consts P S ∧ S 1 = [] ∧
    S 10 = Schnorr.sc P a.val ++ pad P (Sw P) ∧ S 11 = Schnorr.sc P b.val ++ pad P (Sw P) ∧
    S 12 = Schnorr.sc P u.val ++ pad P (Sw P) ∧ S 13 = Schnorr.sc P v.val ++ pad P (Sw P) ∧
    S 14 = c ++ pad P p.chalLen := by
    simp only [S,setupResp,run_seq]
    rw [run_skip _ (paramWord P p H) (encodeTuple [pair P a b, Y, pair P u v, c]) (hI.t0.trans (frame_append _ _)) (prefixLen P p H) rfl]
    rw [run_rd (o := 17) (by decide) _ (pair P a b) (encodeTuple [Y,pair P u v,c]) [] (by simp [frame_append,Prog.encodeTuple_nil]) _ (pair_len P a b)]
    rw [run_skipW _ Y (encodeTuple [pair P u v,c]) (by simp [frame_append]) P.width hY]
    rw [run_rd (o := 18) (by decide) _ (pair P u v) (encodeTuple [c]) [] (by simp [frame_append,Prog.encodeTuple_nil]) _ (pair_len P u v)]
    rw [run_rd (o := 14) (by decide) _ (c) ([]) (pad P p.chalLen) (by simp [frame_append,Prog.encodeTuple_nil]) _ (hc)]
    rw [run_pair P 10 11 17 (by decide) (by decide) (by decide) _ a b (by simp [hI.blank 17 (by decide)])]
    rw [run_pair P 12 13 18 (by decide) (by decide) (by decide) _ u v (by simp [hI.blank 18 (by decide)])]
    have hC := hI.consts
    constructor
    · intro j hj
      have hn : ∀ i : Fin 42, i.val < 19 → j ≠ i := by intro i hi e; subst j; omega
      simp [hn 0 (by decide),hn 10 (by decide),hn 11 (by decide),hn 12 (by decide),hn 13 (by decide),hn 14 (by decide),hn 17 (by decide),hn 18 (by decide),hI.blank j (by omega : 10 ≤ j.val)]
    constructor
    · constructor <;> simp [hC.h3,hC.h4,hC.h5,hC.h6,hC.h7,hC.h8,hC.h9]
    · simp [hI.t1,hI.blank 10 (by decide),hI.blank 11 (by decide),hI.blank 12 (by decide),hI.blank 13 (by decide),hI.blank 14 (by decide),hI.blank 17 (by decide),hI.blank 18 (by decide)]
  obtain ⟨hb,hconst,h1,h10,h11,h12,h13,h14⟩ := facts
  obtain ⟨o17,o12,o1⟩ := run_coreResp hv S hb hconst a b u v _ 
    (padded hv _ _ _ h10) (padded hv _ _ _ h11) (padded hv _ _ _ h12) (padded hv _ _ _ h13)
    (challenge_at p hv hq _ _ _ hc h14)
  exact congrArg PMF.pure (run_post P hv _ _ _ o17 o12 (o1.trans h1))

theorem out_Ext (hv : P.Valid) (hq : 2^p.chalLen ≤ P.q) (H Y : List Bool) (hY : Y.length = P.width)
    (a b u v : ZMod P.q) (c : List Bool) (hc : SigmaProtocol.IsChal p c) (T d : List Bool) (hT : T.length = P.width)
    (hd : SigmaProtocol.IsChal p d) (hne : c ≠ d) :
    (machineExt P p H).run (encodeTuple [paramWord P p H, Y, T, c, pair P a b, d, pair P u v]) =
      PMF.pure (encodeTuple [pair P ((a-u)*(LinearSigma.challenge P.q c - LinearSigma.challenge P.q d)⁻¹) ((b-v)*(LinearSigma.challenge P.q c - LinearSigma.challenge P.q d)⁻¹)]) := by
  haveI := Schnorr.fact_q hv
  have hc' : c.length = p.chalLen := hc
  have hd' : d.length = p.chalLen := hd
  rw [machineExt,run_machB (shapeExt P p H),BitString.uniformList_zero,PMF.pure_map,
    List.take_of_length_le (by simp [cap,prefixLen,Prog.encodeTuple_cons,Prog.encodeTuple_nil,hY,pair_len,hc',hd',hT]; omega)]
  let input := encodeTuple [paramWord P p H, Y, T, c, pair P a b, d, pair P u v]
  let S := run (setupExt P p H) (Function.update (inputStore 0 input) 2 [])
  have hI := init_setupC P input []
  have facts : Blank19 S ∧ Consts P S ∧ S 1 = [] ∧
    S 10 = Schnorr.sc P a.val ++ pad P (Sw P) ∧ S 11 = Schnorr.sc P b.val ++ pad P (Sw P) ∧
    S 12 = Schnorr.sc P u.val ++ pad P (Sw P) ∧ S 13 = Schnorr.sc P v.val ++ pad P (Sw P) ∧
    S 14 = c ++ pad P p.chalLen ∧ S 15 = d ++ pad P p.chalLen := by
    simp only [S,setupExt,run_seq]
    rw [run_skip _ (paramWord P p H) (encodeTuple [Y, T, c, pair P a b, d, pair P u v]) (hI.t0.trans (frame_append _ _)) (prefixLen P p H) rfl]
    rw [run_skip2 _ Y T (encodeTuple [c,pair P a b,d,pair P u v]) (by simp [frame_append]) P.width hY hT]
    rw [run_rd (o := 14) (by decide) _ (c) (encodeTuple [pair P a b,d,pair P u v]) (pad P p.chalLen) (by simp [frame_append,Prog.encodeTuple_nil]) _ (hc)]
    rw [run_rd (o := 17) (by decide) _ (pair P a b) (encodeTuple [d,pair P u v]) [] (by simp [frame_append,Prog.encodeTuple_nil]) _ (pair_len P a b)]
    rw [run_rd (o := 15) (by decide) _ (d) (encodeTuple [pair P u v]) (pad P p.chalLen) (by simp [frame_append,Prog.encodeTuple_nil]) _ (hd)]
    rw [run_rd (o := 18) (by decide) _ (pair P u v) ([]) [] (by simp [frame_append,Prog.encodeTuple_nil]) _ (pair_len P u v)]
    rw [run_pair P 10 11 17 (by decide) (by decide) (by decide) _ a b (by simp [hI.blank 17 (by decide)])]
    rw [run_pair P 12 13 18 (by decide) (by decide) (by decide) _ u v (by simp [hI.blank 18 (by decide)])]
    have hC := hI.consts
    constructor
    · intro j hj
      have hn : ∀ i : Fin 42, i.val < 19 → j ≠ i := by intro i hi e; subst j; omega
      simp [hn 0 (by decide),hn 10 (by decide),hn 11 (by decide),hn 12 (by decide),hn 13 (by decide),hn 14 (by decide),hn 17 (by decide),hn 18 (by decide),hn 15 (by decide),hI.blank j (by omega : 10 ≤ j.val)]
    constructor
    · constructor <;> simp [hC.h3,hC.h4,hC.h5,hC.h6,hC.h7,hC.h8,hC.h9]
    · simp [hI.t1,hI.blank 10 (by decide),hI.blank 11 (by decide),hI.blank 12 (by decide),hI.blank 13 (by decide),hI.blank 14 (by decide),hI.blank 17 (by decide),hI.blank 18 (by decide),hI.blank 15 (by decide)]
  obtain ⟨hb,hconst,h1,h10,h11,h12,h13,h14,h15⟩ := facts
  have hn : LinearSigma.challenge P.q c - LinearSigma.challenge P.q d ≠ 0 := by
    intro hz
    have e := (ZMod.natCast_eq_natCast_iff' ..).mp (sub_eq_zero.mp hz)
    have ltC := (Schnorr.cval_lt c).trans_le (hc ▸ hq)
    have ltD := (Schnorr.cval_lt d).trans_le (hd ▸ hq)
    rw [Nat.mod_eq_of_lt ltC,Nat.mod_eq_of_lt ltD] at e
    exact hne (Schnorr.cval_inj _ _ (hc.trans hd.symm) e)
  obtain ⟨o17,o12,o1⟩ := run_coreExt hv S hb hconst a b u v _ _ 
    (padded hv _ _ _ h10) (padded hv _ _ _ h11) (padded hv _ _ _ h12) (padded hv _ _ _ h13)
    (challenge_at p hv hq _ _ _ hc h14) (challenge_at p hv hq _ _ _ hd h15) hn
  exact congrArg PMF.pure (run_post P hv _ _ _ o17 o12 (o1.trans h1))

end Foundations.Okamoto.Scalar
