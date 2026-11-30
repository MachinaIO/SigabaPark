import Definitions.Def_Foundations_SigmaShares

/-! # The bit-string OR simulator
An independent fair share is drawn on tape, the right share is computed
by XOR, and both supplied fixed-challenge simulators run on their respective
public statements. The public output is a commitment pair and a response
triple revealing only the left share and the two responses. -/
set_option maxRecDepth 8192
namespace Foundations.SigmaORView
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing SigmaShares GQTape
open RSAHashWires RSAHashStages ShamirRoot GlueP GGMHM
noncomputable def coins (h : ℕ) : Stage :=
  ⟨pM (coinsL 41 37 h) 0,KM*(3*h+2)^2,by
    simpa [pcount_coinsL,Nat.add_assoc] using cost_pM_le _ (lf_coinsL (41:Fin 42) 37 h) 0⟩

theorem coins_run (h : ℕ) : (coins h).M.run []=uniformWord h := by
  rw [coins,run_pM_law _ (lf_coinsL ..) _ _ (by decide),law_coinsL (by decide) h _ (by simp [inputStore]),PMF.map_comp]
  simp only [Function.comp_def,Function.update_self,inputStore,List.nil_append]
  exact PMF.map_id _

def report (v : Wd × Wd) := encodeTuple [v.1,v.2]
def assembled (d : Wd) (l r : Wd × Wd) := encodeTuple [encodeTuple [l.1,r.1],encodeTuple [d,l.2,r.2]]
def reorder := tuple [.reg 1,.reg 2,.reg 3,.reg 0]
def unpacked (r s : ℕ) := tuple [firstField 0 r,secondField 0 r s,.reg 1]
noncomputable def finish (u v h a b j k : ℕ) (M N : Machine) :=
  let r := limbs2 a j
  let s := limbs2 b k
  seq (save [h,u,v,h] reorder (orStage u v h r s M N))
    (seq (route [limbs2 r s,h,u,v,h] (unpacked r s)) (route [r,s,h] (arrange a b j k true)))
noncomputable def simulator (u v h a b j k : ℕ) (M N : Machine) :=
  seq (save [u,v,h] (.literal []) (coins h)) (finish u v h a b j k M N)

theorem len_report (p : Wd × Wd) : (report p).length=limbs2 p.1.length p.2.length := by
  simp [report,limbs2,encodeTuple_cons,encodeTuple_nil];omega

theorem finish_run (u v h a b j k : ℕ) (M N : Machine) (x y c d : Wd)
    (hx : x.length=u) (hy : y.length=v) (hc : c.length=h) (hd : d.length=h)
    (μ ν : PMF (Wd × Wd)) (ml : M.run (request x d)=μ.map report)
    (mr : N.run (request y (OTP.xorWord c d))=ν.map report)
    (sl : ∀ l∈μ.support,l.1.length=a ∧ l.2.length=j)
    (sr : ∀ r∈ν.support,r.1.length=b ∧ r.2.length=k) :
    (finish u v h a b j k M N).M.run (encodeTuple [d,x,y,c])=SigmaCompose.pair μ ν (assembled d) := by
  let R := limbs2 a j
  let S := limbs2 b k
  have L : ∀ w∈(M.run (request x d)).support,w.length=R := by
    intro w hw;rw [ml,PMF.mem_support_map_iff] at hw;obtain ⟨l,hl,rfl⟩ := hw
    rw [len_report,(sl l hl).1,(sl l hl).2]
  have H : ∀ w∈(N.run (request y (OTP.xorWord c d))).support,w.length=S := by
    intro w hw;rw [mr,PMF.mem_support_map_iff] at hw;obtain ⟨r,hr,rfl⟩ := hw
    rw [len_report,(sr r hr).1,(sr r hr).2]
  have br := or_run u v h R S M N x y c d hx hy hc hd L H
  rw [ml,mr,SigmaCompose.pair_inputs] at br
  have sv := save_law [h,u,v,h] reorder (orStage u v h R S M N) [d,x,y,c] (by simp [*])
  have ee : eval id (encodeTuple [d,x,y,c]) [d,x,y,c] reorder=encodeTuple [x,y,c,d] := by simp [reorder,eval]
  rw [ee,br] at sv
  unfold finish
  rw [ShamirRoot.seq,Machine.run_andThenLin,sv,PMF.bind_map]
  simp only [SigmaCompose.pair,PMF.bind_bind,PMF.bind_map]
  apply RSATDF.MachAssembly.bind_congr_support
  intro l hl
  rw [←PMF.bind_pure_comp]
  apply RSATDF.MachAssembly.bind_congr_support
  intro r hr
  have ll : (report l).length=R := by rw [len_report,(sl l hl).1,(sl l hl).2]
  have rr : (report r).length=S := by rw [len_report,(sr r hr).1,(sr r hr).2]
  let ws := [encodeTuple [report l,report r],d,x,y,c]
  have inp : ws.map List.length=[limbs2 R S,h,u,v,h] := by
    have eq := len_report (report l,report r)
    change (encodeTuple [report l,report r]).length=limbs2 (report l).length (report r).length at eq
    simp [ws,eq,ll,rr,hx,hy,hc,hd]
  have r1 := route_run _ (unpacked R S) ws inp
  have fa := firstField_eval ws 0 (report l) (report r) rfl
  have fb := secondField_eval ws 0 (report l) (report r) rfl
  rw [ll] at fa
  rw [ll,rr] at fb
  have e1 : eval id (encodeTuple ws) ws (unpacked R S)=encodeTuple [report l,report r,d] := by
    simp only [unpacked,eval_tuple,List.map_cons,List.map_nil,fa,fb];rfl
  rw [e1] at r1
  change (ShamirRoot.seq _ _).M.run (encodeTuple ws)=PMF.pure (assembled d l r)
  rw [followed _ _ _ _ r1]
  have arr := arrange_eval l.1 r.1 l.2 r.2 d true
  rw [(sl l hl).1,(sl l hl).2,(sr r hr).1,(sr r hr).2] at arr
  have last := route_run [R,S,h] (arrange a b j k true) [report l,report r,d] (by simp [ll,rr,hd])
  rw [last]
  exact congrArg PMF.pure arr

theorem run_simulator (u v h a b j k : ℕ) (M N : Machine) (x y c : Wd)
    (hx : x.length=u) (hy : y.length=v) (hc : c.length=h)
    (μ ν : Wd → PMF (Wd × Wd))
    (ml : ∀ d,d.length=h → M.run (request x d)=(μ d).map report)
    (mr : ∀ d,d.length=h → N.run (request y d)=(ν d).map report)
    (sl : ∀ d,d.length=h → ∀ l∈(μ d).support,l.1.length=a ∧ l.2.length=j)
    (sr : ∀ d,d.length=h → ∀ r∈(ν d).support,r.1.length=b ∧ r.2.length=k) :
    (simulator u v h a b j k M N).M.run (encodeTuple [x,y,c]) = (uniformWord h).bind fun d =>
      SigmaCompose.pair (μ d) (ν (OTP.xorWord c d)) (assembled d) := by
  have sv := save_law [u,v,h] (.literal []) (coins h) [x,y,c] (by simp [*])
  simp only [eval,List.map_nil,coins_run] at sv
  rw [simulator,ShamirRoot.seq,Machine.run_andThenLin,sv,PMF.bind_map]
  apply RSATDF.MachAssembly.bind_congr_support
  intro d hd
  have l := BitString.length_of_mem_support_uniformList hd
  have r : (OTP.xorWord c d).length=h := by simp [hc]
  simp only [Function.comp_apply]
  exact finish_run u v h a b j k M N x y c d hx hy hc l _ _ (ml _ l) (mr _ r) (sl _ l) (sr _ r)

end Foundations.SigmaORView
