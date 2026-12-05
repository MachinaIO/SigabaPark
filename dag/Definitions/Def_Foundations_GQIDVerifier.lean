import Definitions.Def_Foundations_GQDirectTape
import Definitions.Def_Foundations_SigmaPacket
/-! # Fixed-clock GQ verifier algorithms for unbounded adversarial fields
The first algorithm samples its challenge independently and stores a fixed-width
commitment. A malformed commitment becomes the zero representative. The second
algorithm routes well-framed verification requests to the checked RSA verifier.
A malformed response produces a zero-key packet that the RSA verifier rejects. -/
namespace Foundations.GQIDVerifier
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open ShamirRoot RSAHashStages RSAHashWires SigmaShares GQTape LamportCanonU
abbrev W := List Bool
def layout (ks : List ℕ) := SigmaPacket.layout (ks.map fun k => List.replicate k none)
theorem layout_match (ks : List ℕ) (ws : List W) :
    FitsWord (layout ks) (encodeTuple ws) ↔ ws.map List.length=ks := by
  rw [layout,SigmaPacket.layout_iff]
  have eq : List.Forall₂ FitsWord (ks.map fun k => List.replicate k none) ws ↔ ws.map List.length=ks := by
    induction ks generalizing ws with
    | nil => cases ws <;> simp
    | cons k ks ih => cases ws <;> simp [wild,ih]
  constructor
  · rintro ⟨ys,e,H⟩;obtain rfl := encodeTuple_injective e;exact eq.mp H
  · intro H;exact ⟨ws,rfl,eq.mpr H⟩
def cut (w : ℕ) (u : W) := if u.length=w then u else toBits w 0
theorem cut_len (w : ℕ) (u : W) : (cut w u).length=w := by unfold cut;split <;> simp_all
def emit := tuple [.reg 0,tuple [.reg 3,.reg 0]]
noncomputable def first (P w h : ℕ) :=
  let ks := [P,w,w]
  let bad := encodeTuple [List.replicate P false,toBits w 0,toBits w 0]
  (SigmaPacket.machine (layout ks) bad).andThenLin
    (seq (save ks (.literal []) (SigmaORView.coins h)) (route (h::ks) emit)).M

theorem first_run (pw vk u : W) (w h : ℕ) (len : vk.length=w) :
    (first pw.length w h).run (encodeTuple [pw,vk,u])=(uniformWord h).map
      (fun c => encodeTuple [c,SchnorrID.vstOf (cut w u) c]) := by
  classical
  let P := pw.length
  let ks := [P,w,w]
  have step (x y t : W) (hx : x.length=P) (hy : y.length=w) (ht : t.length=w) :
      (seq (save ks (.literal []) (SigmaORView.coins h)) (route (h::ks) emit)).M.run (encodeTuple [x,y,t])=
        (uniformWord h).map (fun c => encodeTuple [c,SchnorrID.vstOf t c]) := by
    have sm := save_law ks (.literal []) (SigmaORView.coins h) [x,y,t] (by simp [ks,hx,hy,ht])
    change _=( (SigmaORView.coins h).M.run []).map _ at sm
    rw [SigmaORView.coins_run] at sm
    rw [ShamirRoot.seq,Machine.run_andThenLin,sm,PMF.bind_map,←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro c hc
    have H : c.length=h := BitString.length_of_mem_support_uniformList hc
    simpa [emit,eval,SchnorrID.vstOf] using route_run (h::ks) emit [c,x,y,t] (by simp [ks,H,hx,hy,ht])
  rw [first,Machine.run_andThenLin,SigmaPacket.run_packet,PMF.pure_bind]
  by_cases hu : u.length=w
  · rw [dite_eq_left ((layout_match ..).mpr (by simp [len,hu])),cut,if_pos hu]
    exact step pw vk u rfl len hu
  · rw [dite_eq_right (fun ok => hu (by simpa [len] using (layout_match ..).mp ok)),cut,if_neg hu]
    exact step _ _ _ (by simp [P]) (by simp) (by simp)

def verifyArg (w h : ℕ) := tuple [.reg 1,firstField 2 w,.cat (secondField 2 w h) (.literal (List.replicate (w-h) false)),.reg 3]
def ks (P w h : ℕ) := [P,w,limbs2 w h,w]
def fallback (P w h : ℕ) := [List.replicate P false,toBits w 0,SchnorrID.vstOf (toBits w 0) (toBits h 0),toBits w 0]
noncomputable def last (P w h n e : ℕ) :=
  (SigmaPacket.machine (layout (ks P w h)) (encodeTuple (fallback P w h))).andThenLin
    ((route (ks P w h) (verifyArg w h)).M.andThenLin (GQChecked.validator w n e))
def packet (vk t c z : W) (w h : ℕ) := encodeTuple [vk,t,SigmaProverFork.extend (w-h) c,z]
theorem route_law (P w h : ℕ) (pw vk t c z : W) (hl : pw.length=P) (hk : vk.length=w)
    (ht : t.length=w) (hc : c.length=h) (hz : z.length=w) :
    (route (ks P w h) (verifyArg w h)).M.run (encodeTuple [pw,vk,SchnorrID.vstOf t c,z])=
      PMF.pure (packet vk t c z w h) := by
  let ws := [pw,vk,SchnorrID.vstOf t c,z]
  have a := firstField_eval ws 2 t c rfl
  have b := secondField_eval ws 2 t c rfl
  rw [ht] at a;rw [ht,hc] at b
  have v : (SchnorrID.vstOf t c).length=limbs2 w h := (SigmaORView.len_report (t,c)).trans (by rw [ht,hc])
  rw [route_run (ks P w h) (verifyArg w h) ws (by simp [ws,ks,v,hl,hk,hz])]
  simp only [verifyArg,eval_tuple,List.map_cons,List.map_nil,a,b,eval,List.map_id];rfl
end Foundations.GQIDVerifier
