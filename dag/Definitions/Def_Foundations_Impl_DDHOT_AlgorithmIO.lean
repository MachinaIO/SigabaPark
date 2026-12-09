import Definitions.Def_Foundations_Impl_DDHOT_Algorithms

/-! # Input parsing and output formatting for the four OT algorithms -/
namespace Foundations.DDHOT.Tape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing
open DHM SchnorrM SchnorrM.SchnorrImpl ElGamalM ElGamalM.ElG NumberKit

theorem pw_len (k t : ℕ) :
    (OT.paramsWord (params k t)).length = 2*k+6*t+6 := by
  simp [OT.paramsWord,params,GGM.length_encodeTuple',unary]; omega

theorem one_reg (P : DLog.ZpParams) (hv : P.Valid) : DHImpl.ONEw P = wide P 0 := by
  simp [wide,DHImpl.ONEw,Nat.mod_eq_of_lt hv.1.one_lt]
theorem gen_reg (P : DLog.ZpParams) (hv : P.Valid) : DHImpl.Gw P = wide P 1 := by
  haveI : Fact (1 < P.q) := ⟨hv.2.1.one_lt⟩
  simp [wide,DHImpl.Gw,ZMod.val_one]

theorem pad_elt (P : DLog.ZpParams) (hv : P.Valid) (a : ZMod P.q) :
    elt P a ++ [false] = wide P a := by
  letI : NeZero P.q := ⟨hv.2.1.ne_zero⟩
  simpa [elt] using padded P hv a.val

theorem choose_reg (P : DLog.ZpParams) (hv : P.Valid) (s : Store 42) (src dst : Fin 42)
    (b : Bool) (hs : s src = [b]) (hg : s 6 = DHImpl.Gw P) (ho : s 4 = DHImpl.ONEw P) :
    run (bitBase src dst) s = Function.update s dst (wide P (bitExp P b)) := by
  cases b <;> simp [bitBase,run_ifBit,hs,hd,run_prim,Prim.apply,hg,ho,one_reg P hv,gen_reg P hv,bitExp]

def parsed (s : Store 42) (src : Fin 42) (js : List (Fin 42)) (ws : List (List Bool)) :=
  Function.update (GlueP.updApp s js ws) src []

theorem read_frames (s : Store 42) (src : Fin 42) (js : List (Fin 42)) (ws : List (List Bool))
    (B : ℕ) (hx : s src = encodeTuple ws) (he : s 18 = []) (hd : src ≠ 18)
    (hl : js.length = ws.length) (hn : src ∉ js) (hn' : (18:Fin 42) ∉ js)
    (hb : ∀ w ∈ ws, w.length < B) :
    run (GlueP.rdL src 18 B js) s = parsed s src js ws :=
  GlueP.run_rdL hd B js ws [] s hl hn hn' hb (by simpa using hx) he

theorem run_nested (P : DLog.ZpParams) (regs : List (Fin 42)) (s : Store 42)
    (h1 : s 1 = []) (h30 : s 30 = []) (h31 : s 31 = [])
    (hw : ∀ u ∈ regs, u ≠ 30 ∧ P.width ≤ (s u).length) :
    run (nested P regs) s 1 =
      encodeTuple [encodeTuple (regs.map fun u => (s u).take P.width)] := by
  let q := regs.map fun u => (s u).take P.width
  have hq : (encodeTuple q).length = regs.length*(2*P.width+1) := by
    rw [GGM.length_encodeTuple']
    have eq : q.map (fun x => 2*x.length+1) = List.replicate regs.length (2*P.width+1) := by
      rw [← List.map_const]
      simp only [q,List.map_map]
      apply List.map_congr_left
      intro u hu
      simp [Function.comp_def,List.length_take,Nat.min_eq_left (hw u hu).2]
    rw [eq,List.sum_replicate_nat]
  have hpre : run (packFrames 30 (regs.map fun j => (j,P.width))) s =
      Function.update s 30 (encodeTuple q) := by
    rw [run_packFrames (by decide) _ _ h31]
    · simp [q,h30,List.map_map,Function.comp_def]
    · intro a ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      exact hw u hu
  rw [nested,run_seq,hpre,run_packFrames (by decide) _ _ (by simp [h31])]
  · simp [h1, ←hq,q,encodeTuple_cons,encodeTuple_nil]
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst a; simp [hq]

theorem elt_eq_iff (P : DLog.ZpParams) (hv : P.Valid) (a b : ZMod P.q) :
    elt P a = elt P b ↔ a = b := by
  letI : NeZero P.q := ⟨hv.2.1.ne_zero⟩
  constructor
  · intro h
    exact ZMod.val_injective P.q (ElGamal.elt_injOn P hv a.val_lt b.val_lt h)
  · rintro rfl; rfl

theorem run_receiverOut (P : DLog.ZpParams) (hv : P.Valid) (s : Store 42)
    (σ : Bool) (a b pad : ZMod P.q) (h1 : s 1 = []) (h11 : s 11 = [σ])
    (h16 : s 16 = elt P a) (h17 : s 17 = elt P b) (h18 : s 18 = wide P pad) (h30 : s 30 = []) :
    run (receiverOut P) s 1 = encodeTuple [[decide ((if σ then b else a) ≠ pad)]] := by
  have ea : (pad = a) ↔ (a = pad) := eq_comm
  have eb : (pad = b) ↔ (b = pad) := eq_comm
  by_cases ha : a = pad <;> by_cases hb : b = pad <;>
  cases σ <;> simp [receiverOut,run_seq,GlueP.run_mvL (by decide : (30:Fin 42) ≠ 18),
    run_ifBit,hd,run_prim,Prim.apply,h11,h30,h18,h17,h16,h1,low,run_emitW,elt_eq_iff P hv,ea,eb,ha,hb]

end Foundations.DDHOT.Tape
