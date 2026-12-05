import Definitions.Def_Foundations_Yao_AuthRedRoute
import Definitions.Def_Foundations_Yao_AuthRedScan
import Definitions.Def_Foundations_Yao_AuthRedNormalize

/-! Compile the routed terminal records and the adversarial output to the
exact queue consumed by the shared PRF batch evaluator. -/
namespace Foundations.Yao.AuthRedQueue
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling GlueP GGMHM ElGamalM PrepWriter PrepRow
abbrev W := List Bool
def packet {κ : ℕ} (es : List (AuthRedScan.Entry κ)) (Y ref : W) :=
  encodeTuple [Turing.MultiTapeTM.frame (encodeTuple (es.map AuthRedScan.record)),encodeTuple [Y,ref]]
def setup (n N : ℕ) : Prog 42 := rdL 1 25 (N+1) [14] ⨾ rdL 2 25 (N+1) [13,26] ⨾
  AuthRedNormalize.code n N ⨾ .prim (.snoc 19 false) ⨾ .prim (.snoc 21 false)
def core (pw z : W) (κ n N : ℕ) := setup n N ⨾ AuthRedScan.scan pw z κ N n
noncomputable def machine (pw z : W) (κ n N : ℕ) := parseM [1,2] (core pw z κ n N) (N+1) N

theorem cert (pw z : W) (κ n N : ℕ) : (core pw z κ n N).LoopFree ∧ (core pw z κ n N).CoinFree := by
  have valid := QueryGuardMachine.seq' (QueryGuardMachine.iter' (AuthRedToken.cert N) n)
    (show QueryGuardMachine.Certified QueryGuardMachine.finalP 6 from ⟨by repeat constructor,rfl,rfl⟩)
  have hv : (AuthRedToken.validate n N).LoopFree := valid.1
  have hc : (AuthRedToken.validate n N).CoinFree := valid.2.1
  have row : (AuthRedRow.row pw z κ).LoopFree := by
    unfold AuthRedRow.row AuthRedRow.lenP AuthRedRow.compareP AuthRedRow.flagsP AuthRedRow.appendFlag
    repeat' first | exact (AuthRedRow.keyW κ).lf 0 | exact (AuthRedRow.jobW pw z κ).lf 0 | exact lf_dropL .. | constructor
  have rowc : (AuthRedRow.row pw z κ).CoinFree := by
    unfold AuthRedRow.row AuthRedRow.lenP AuthRedRow.compareP AuthRedRow.flagsP AuthRedRow.appendFlag
    repeat' first | exact (AuthRedRow.keyW κ).cf 0 | exact (AuthRedRow.jobW pw z κ).cf 0 | exact cf_dropL .. | rfl |
      apply SchnorrM.SchnorrImpl.cf_seq | apply Bool.and_eq_true_iff.mpr;constructor
  have hs : (AuthRedScan.step pw z κ N).LoopFree := ⟨lf_rdN ..,lf_rdN ..,trivial,row,trivial,trivial⟩
  have hsc : (AuthRedScan.step pw z κ N).CoinFree := by
    unfold AuthRedScan.step
    repeat' first | exact cf_rdN .. | exact rowc | rfl | apply SchnorrM.SchnorrImpl.cf_seq
  have hn : (AuthRedNormalize.code n N).LoopFree :=
    ⟨trivial,hv,⟨trivial,loopFree_putW ..⟩,trivial⟩
  have hnc : (AuthRedNormalize.code n N).CoinFree := by
    unfold AuthRedNormalize.code
    exact SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq hc
      (SchnorrM.SchnorrImpl.cf_seq (Bool.and_eq_true_iff.mpr ⟨rfl,coinFree_putW ..⟩) rfl))
  refine ⟨⟨⟨lf_rdL ..,lf_rdL ..,hn,trivial,trivial⟩,loopFree_iter _ _ hs _,(AuthRedScan.finish N).lf 0⟩,?_⟩
  unfold core setup AuthRedScan.scan
  repeat' first | exact hnc | exact cf_rdL .. | exact (AuthRedScan.finish N).cf 0 |
    exact coinFree_iter 0 _ hsc n | rfl | apply SchnorrM.SchnorrImpl.cf_seq

theorem run_machine (p : Params) (pw z : W) (κ N : ℕ) (es : List (AuthRedScan.Entry κ)) (Y ref : W)
    (hT : es.map AuthRedScan.token = AuthRedNormalize.tokens p Y) (hm : es.length = p.outputs)
    (hb : (packet es Y ref).length ≤ N) (hn : p.outputs ≤ N) :
    (machine pw z κ p.outputs N).run (packet es Y ref) =
      PMF.pure (encodeTuple (es.map (AuthRedScan.job pw z)) ++ AuthRedBatch.acc (es.any AuthRedScan.off)
        (es.map AuthRedScan.eligible) ref) := by
  let raw := encodeTuple (es.map AuthRedScan.record)
  let aux := encodeTuple [Y,ref]
  have hl := hb
  simp only [packet,PRFMAC.length_two,Turing.MultiTapeTM.length_frame] at hl
  have hr : raw.length ≤ N := by unfold raw;omega
  have hy : Y.length ≤ N := by omega
  let s := ld ([1,2] : List (Fin 42)) [Turing.MultiTapeTM.frame raw,aux]
  let u := Function.update (updApp s [14] [raw]) (1 : Fin 42) []
  let v := Function.update (updApp u [13,26] [Y,ref]) (2 : Fin 42) []
  have hu : run (rdL 1 25 (N+1) [14]) s = u := by
    apply run_rdL (by decide) _ _ _ [] _ rfl (by decide) (by decide)
    · intro w hw;rcases List.mem_singleton.mp hw with rfl;omega
    · simp [s,ld,updApp,Prog.encodeTuple_single]
    · simp [s,ld,updApp]
  have hv : run (rdL 2 25 (N+1) [13,26]) u = v := by
    apply run_rdL (by decide) _ _ _ [] _ rfl (by decide) (by decide)
    · intro w hw;simp at hw;rcases hw with rfl|rfl <;> omega
    · simp [u,s,aux,ld,updApp]
    · simp [u,s,ld,updApp]
  let w := run (AuthRedNormalize.code p.outputs N) v
  obtain ⟨h13,h41,keep⟩ := AuthRedNormalize.run_code p N Y v (by simp [v,u,s,ld,updApp])
    (by simp [v,u,updApp]) hy
  change w 13 = _ at h13
  change w 41 = _ at h41
  change ∀ i : Fin 42, _ → w i = _ at keep
  let t := Function.update (Function.update w (19 : Fin 42) [false]) 21 [false]
  have he : run (setup p.outputs N) s = t := by
    rw [setup,run_seq,hu,run_seq,hv,run_seq]
    change run (.prim (.snoc 19 false) ⨾ .prim (.snoc 21 false)) w = _
    simp [run_seq,run_prim,Prim.apply,keep,t,v,u,s,ld,updApp]
  have ready : AuthRedScan.Ready es false [] ref t := by
    constructor <;> simp [t,h13,keep,hT,v,u,s,ld,updApp,raw]
  have bound (e : AuthRedScan.Entry κ) (hm' : e ∈ es) :
      (AuthRedScan.record e).length ≤ N ∧ (AuthRedScan.token e).length ≤ N := by
    refine ⟨(AuthRedToken.member (List.mem_map_of_mem (f := AuthRedScan.record) hm')).trans hr,?_⟩
    have hh := List.mem_map_of_mem (f := AuthRedScan.token) hm'
    rw [hT] at hh
    obtain ⟨i,hi,hh⟩ := List.mem_map.mp hh
    rw [← hh]
    cases h : decodeArgs p.outputs Y with
    | none => simp [tokAt,h]
    | some xs =>
      obtain ⟨hl',he'⟩ := decodeArgs_some h
      have hi' : i < xs.length := by simpa [hl'] using List.mem_range.mp hi
      simp only [tokAt,h,Option.getD_some,List.getD_eq_getElem _ _ hi']
      exact (AuthRedToken.member (List.getElem_mem hi')).trans (he' ▸ hy)
  rw [machine,packet,run_parseM _ (by unfold Reserved;decide) _ (cert ..).1 (cert ..).2 _ _ _ rfl
    (by intro a ha;simp at ha;rcases ha with rfl|rfl <;> simp only [Turing.MultiTapeTM.length_frame,PRFMAC.length_two] <;> omega) hb]
  change PMF.pure (run (core pw z κ p.outputs N) s 41) = _
  rw [core,run_seq,he,← hm,AuthRedScan.run_scan _ _ _ _ es t false [] ref ready bound (by simp [hm,hn]) (by omega)]
  simp [t,h41]

end Foundations.Yao.AuthRedQueue
