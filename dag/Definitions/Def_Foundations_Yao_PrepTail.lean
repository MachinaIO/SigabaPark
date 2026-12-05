import Definitions.Def_Foundations_Yao_PrepRowLaw
import Definitions.Def_Foundations_Yao_PrepRowCost

/-! Finish the job queue with the circuit and the framed active tokens of
wire zero and every input wire. -/
namespace Foundations.Yao.PrepTail
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling GlueP ElGamalM GGMHM PrepWriter PrepRow PrepRowLaw

def field (κ : ℕ) := framed (token 5 κ (atBit 5 4))
def one (κ bits : ℕ) : Prog 42 := DHM.unframeN 5 26 bits ⨾ (field κ).code 1 ⨾ .prim (.clear 5)
def loop (κ bits m : ℕ) : Prog 42 := iter 41 (one κ bits) m

theorem run_loop (κ bits : ℕ) (ds : List (Data κ)) (tail : Word) (s : Store 42)
    (hl : ∀ d ∈ ds, d.raw.length = bits) (h26 : s 26 = encodeTuple (ds.map Data.raw) ++ tail)
    (h5 : s 5 = []) (h40 : s 40 = []) :
    run (loop κ bits ds.length) s 41 =
      s 41 ++ QueryBytes.enc 1 (encodeTuple (ds.map fun d => d.token d.active)) := by
  induction ds generalizing s with
  | nil => simp [loop,iter,Prog.encodeTuple_nil,QueryBytes.enc]
  | cons d ds ih =>
    let rest := encodeTuple (ds.map Data.raw) ++ tail
    let u := Function.update (Function.update s (5 : Fin 42) d.raw) 26 rest
    have hu : run (DHM.unframeN 5 26 bits) s = u := by
      rw [← hl d (by simp),DHM.run_unframeN (by decide) d.raw rest s (by simpa [rest,Prog.encodeTuple_cons,List.append_assoc] using h26)]
      simp [u,h5]
    have hraw : env u 5 = d.raw := by simp [env,port,u]
    have ht : (field κ).value (env u) = Turing.MultiTapeTM.frame (d.token d.active) := by
      change Turing.MultiTapeTM.frame ((token 5 κ (atBit 5 4)).value (env u)) = _
      rw [token_value d 5 _ _ hraw,(flags d 5 _ hraw).2.2.2]
    let v := Function.update (put u (QueryBytes.enc 1 (Turing.MultiTapeTM.frame (d.token d.active)))) (5 : Fin 42) []
    have hv : run (one κ bits) s = v := by
      rw [one,run_seq,hu,run_seq,(field κ).run_code _ _ (by simp [u,h40]),ht,run_prim];rfl
    change run (one κ bits ⨾ loop κ bits ds.length) s 41 = _
    rw [run_seq,hv,ih v (fun r hr => hl r (by simp [hr])) (by simp [v,u,put,rest]) (by simp [v]) (by simp [v,u,put,h40])]
    simp [v,u,put,Prog.encodeTuple_cons,QueryBytes.enc_append,List.append_assoc]

def core (p : Params) (κ B : ℕ) : Prog 42 := (framed (slice 36 0 B)).code 0 ⨾ .prim (.copy 26 29) ⨾
  loop κ (PrepBank.bits p κ) (p.inputs+1) ⨾ NumberKit.emitW 41 [false]

theorem raw_list {p : Params} (ι κ j : ℕ) (seed : Word) (V : ℕ → Bool) :
    PrepBank.records p ι κ j seed V = (List.ofFn (fun w : Fin (nW p) => data ι κ j seed V w)).map Data.raw := by
  apply List.ext_getElem
  · simp [PrepBank.records,PrepBank.length_pack,HybridLayout.wires]
  · intro i hi hj
    have h : i < nW p := by simpa [PrepBank.records,PrepBank.length_pack,HybridLayout.wires] using hi
    have hh := get_record ι κ j seed V (⟨i,h⟩ : Fin (nW p))
    rw [List.getD_eq_getElem _ _ hi] at hh
    simpa using hh

theorem run_core {p : Params} (ι κ j B : ℕ) (seed : Word) (V : ℕ → Bool) (c : Word) (s : Store 42)
    (hc : c.length ≤ B) (h36 : s 36 = c) (h5 : s 5=[]) (h40 : s 40=[])
    (h29 : s 29 = encodeTuple (PrepBank.records p ι κ j seed V)) :
    let ρ := (OneShotSeed.decode p ι κ seed).1
    run (core p κ B) s 41 = s 41 ++ encodeTuple [c,encodeTuple ((List.range (p.inputs+1)).map
      fun w => tokOf (rOf ρ) (kOf ρ) w (V w))] := by
  intro ρ
  let allD := List.ofFn (fun w : Fin (nW p) => data ι κ j seed V w)
  let ds := allD.take (p.inputs+1)
  have hg : allD.length = nW p := by simp [allD]
  have hds : ds.length = p.inputs+1 := by simp [ds,hg,nW]
  have hrec := raw_list (p := p) ι κ j seed V
  change _ = allD.map Data.raw at hrec
  have hb : ∀ d ∈ ds, d.raw.length = PrepBank.bits p κ := by
    intro d hd
    have hm : d.raw ∈ PrepBank.records p ι κ j seed V := hrec ▸ List.mem_map_of_mem (List.mem_of_mem_take hd)
    exact PrepBank.bound_pack j 0 _ (HybridLayout.good p ι κ seed V) _ hm
  have hy : ds.map (fun d => d.token d.active) = (List.range (p.inputs+1)).map
      (fun w => tokOf (rOf ρ) (kOf ρ) w (V w)) := by
    apply List.ext_getElem
    · simp [hds]
    · intro i h₁ h₂
      have hi : i < nW p := by simp only [List.length_map,hds] at h₁;unfold nW;omega
      simp [ds,allD,data_token,ρ];rfl
  let u := put s (Turing.MultiTapeTM.frame c)
  let v := Function.update u (26 : Fin 42) (s 29)
  have hu : run ((framed (slice 36 0 B)).code 0) s = u := by
    rw [(framed _).run_code 0 s h40,QueryBytes.enc_zero];simp [u,framed,slice,env,port,h36,List.take_of_length_le hc]
  have hv : Prim.apply (.copy 26 29) u = v := by simp [Prim.apply,v,u,put]
  have h26 : v 26 = encodeTuple (ds.map Data.raw) ++ encodeTuple ((allD.drop (p.inputs+1)).map Data.raw) := by
    simp only [v,Function.update_self,h29,hrec,ds,← GarblePrep.enc_append,← List.map_append,List.take_append_drop]
  have hl := run_loop κ (PrepBank.bits p κ) ds _ v hb h26 (by simp [v,u,put,h5]) (by simp [v,u,put,h40])
  rw [hds,hy] at hl
  rw [core,run_seq,hu,run_seq,run_prim,hv,run_seq,NumberKit.run_emitW,Function.update_self,hl]
  have hm (w : Word) : QueryBytes.enc 1 w ++ [false] = Turing.MultiTapeTM.frame w := by
    simpa [QueryBytes.enc_zero,QueryBytes.mark,QueryBytes.cell] using (QueryBytes.enc_frame 0 w).symm
  simp [v,u,put,Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.append_assoc,hm]

theorem cert (p : Params) (κ B : ℕ) : (core p κ B).LoopFree ∧ (core p κ B).CoinFree ∧
    pcount (core p κ B) ≤ 30*(B+3)+(p.inputs+1)*(3*PrepBank.bits p κ+2+3000*(κ+1))+5 := by
  let w := framed (slice 36 0 B)
  have ho : (one κ (PrepBank.bits p κ)).LoopFree := ⟨DHM.lf_unframeN ..,(field κ).lf _,trivial⟩
  have hcf : (one κ (PrepBank.bits p κ)).CoinFree := Bool.and_eq_true_iff.mpr
    ⟨DHM.cf_unframeN ..,Bool.and_eq_true_iff.mpr ⟨(field κ).cf _,rfl⟩⟩
  have hl := coinFree_iter (41 : Fin 42) _ hcf (p.inputs+1)
  have hcnt := (field κ).count 1
  have hbd := PrepRowCost.token_bound 5 κ
  change (field κ).bound ≤ _ at hbd
  have hfirst := w.count 0
  have hf := w.cf 0
  have hh := NumberKit.coinFree_emitW (41 : Fin 42) [false]
  refine ⟨⟨w.lf _,trivial,loopFree_iter _ _ ho _,DHM.lf_emitW ..⟩,?_,?_⟩
  · change (w.code 0 ⨾ .prim (.copy 26 29) ⨾ iter 41 _ _ ⨾ _).CoinFree
    simp_all [CoinFree,coinFreeB]
  · change pcount (w.code 0 ⨾ .prim (.copy 26 29) ⨾ iter 41 _ _ ⨾ _) ≤ _
    simp only [pcount,pcount_iter,one,DHM.pcount_unframeN,DHM.pcount_emitW,List.length_cons,List.length_nil]
    have h1 : pcount (w.code 0) ≤ 30*(B+3) := by change pcount (w.code 0) ≤ (2^0+1)*(2*(0+6*B+5)+1) at hfirst;omega
    have h2 : 3*PrepBank.bits p κ+1+(pcount ((field κ).code 1)+1) ≤
        3*PrepBank.bits p κ+2+3000*(κ+1) := by norm_num at hcnt;omega
    have h3 := Nat.mul_le_mul_left (p.inputs+1) h2
    omega

end Foundations.Yao.PrepTail
