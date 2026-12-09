import Definitions.Def_Foundations_Yao_AuthRedRow

/-! Compile aligned streams of circuit-output records and decoded tokens to
a complete batch queue, including the terminal accumulator. -/
namespace Foundations.Yao.AuthRedScan
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling GlueP GGMHM ElGamalM PrepWriter PrepRow
abbrev W := List Bool
abbrev Entry (κ : ℕ) := Data κ × W
def record {κ : ℕ} (e : Entry κ) := e.1.raw
def token {κ : ℕ} (e : Entry κ) := e.2
def job (pw z : W) {κ : ℕ} (e : Entry κ) := AuthRedRow.request pw z κ e.2.tail
def off {κ : ℕ} (e : Entry κ) := AuthRedRow.off e.1 e.2.tail
def eligible {κ : ℕ} (e : Entry κ) := AuthRedRow.eligible e.1 e.2.tail

def step (pw z : W) (κ N : ℕ) : Prog 42 :=
  rdN 15 14 25 (N+1) ⨾ rdN 16 13 25 (N+1) ⨾ .prim (.tail 16) ⨾
    AuthRedRow.row pw z κ ⨾ .prim (.clear 15) ⨾ .prim (.clear 16)
def finish (N : ℕ) := tuple [slice 21 0 1,slice 22 0 N,slice 26 0 N]
def scan (pw z : W) (κ N m : ℕ) := iter 0 (step pw z κ N) m ⨾ (finish N).code 0

structure Ready {κ : ℕ} (es : List (Entry κ)) (b : Bool) (flags ref : W) (s : Store 42) : Prop where
  tokens : s 13 = encodeTuple (es.map token)
  records : s 14 = encodeTuple (es.map record)
  raw : s 15 = []
  key : s 16 = []
  sentinel : s 19 = [false]
  sticky : s 21 = [b]
  bits : s 22 = flags
  scratch : s 25 = []
  reference : s 26 = ref
  tmp : s 40 = []

theorem run_step (pw z : W) (κ N : ℕ) (e : Entry κ) (es : List (Entry κ)) (s : Store 42)
    (b : Bool) (flags ref : W) (hs : Ready (e::es) b flags ref s)
    (hr : (record e).length ≤ N) (ht : (token e).length ≤ N) :
    let s' := run (step pw z κ N) s
    Ready es (b || off e) (flags++[eligible e]) ref s' ∧ s' 41 = s 41 ++ Turing.MultiTapeTM.frame (job pw z e) := by
  let u := Function.update (Function.update s (15 : Fin 42) (record e)) 14 (encodeTuple (es.map record))
  have hu : run (rdN 15 14 25 (N+1)) s = u := by
    rw [run_rdN (by decide) (by decide) (by decide) (record e) (encodeTuple (es.map record))
      _ _ (by simpa [Prog.encodeTuple_cons] using hs.records) hs.scratch (by omega)]
    simp [u,hs.raw]
  let v := Function.update (Function.update u (16 : Fin 42) (token e)) 13 (encodeTuple (es.map token))
  have hv : run (rdN 16 13 25 (N+1)) u = v := by
    rw [run_rdN (by decide) (by decide) (by decide) (token e) (encodeTuple (es.map token))
      _ _ (by simpa [u,Prog.encodeTuple_cons] using hs.tokens) (by simp [u,hs.scratch]) (by omega)]
    simp [v,u,hs.key]
  let t := Prim.apply (.tail 16) v
  let r := run (AuthRedRow.row pw z κ) t
  have h := AuthRedRow.run_row pw z κ e.1 (token e).tail t b (by simp [t,Prim.apply,v,u,record])
    (by simp [t,Prim.apply,v]) (by simp [t,Prim.apply,v,u,hs.sentinel]) (by simp [t,Prim.apply,v,u,hs.sticky])
    (by simp [t,Prim.apply,v,u,hs.tmp])
  obtain ⟨hout,hoff,hflag,hkeep⟩ := h
  change r 41 = _ at hout
  change r 21 = _ at hoff
  change r 22 = _ at hflag
  change ∀ i : Fin 42, _ → r i = _ at hkeep
  dsimp only
  rw [step,run_seq,hu,run_seq,hv,run_seq,run_prim]
  change (Ready _ _ _ _ (run (_ ⨾ _) r)) ∧ _
  simp only [run_seq,run_prim,Prim.apply]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
    simp [hkeep,hoff,hflag,hout,t,Prim.apply,v,u,hs.sentinel,hs.bits,hs.reference,hs.scratch,hs.tmp,
      token,off,eligible,job]
  simpa [r,t,Prim.apply,v,u,token,job] using hout

theorem run_scan (pw z : W) (κ N : ℕ) (es : List (Entry κ)) (s : Store 42) (b : Bool) (flags ref : W)
    (hs : Ready es b flags ref s) (hl : ∀ e ∈ es, (record e).length ≤ N ∧ (token e).length ≤ N)
    (hn : flags.length+es.length ≤ N) (hRef : ref.length ≤ N) :
    run (scan pw z κ N es.length) s 41 =
      s 41 ++ encodeTuple (es.map (job pw z)) ++ AuthRedBatch.acc (b || es.any off) (flags++es.map eligible) ref := by
  induction es generalizing b flags s with
  | nil =>
    simp only [scan,List.length_nil,iter,run_seq,run_prim,Prim.apply,Function.update_eq_self]
    rw [(finish N).run_code _ _ hs.tmp]
    simp [finish,value_tuple,put,QueryBytes.enc_zero,
      env,port,slice,hs.sticky,hs.bits,hs.reference,List.take_of_length_le (by simpa using hn),
      List.take_of_length_le hRef,AuthRedBatch.acc,Prog.encodeTuple_nil]
  | cons e es ih =>
    let v := run (step pw z κ N) s
    obtain ⟨ready,ho⟩ := run_step pw z κ N e es s b flags ref hs (hl e (by simp)).1 (hl e (by simp)).2
    change run (step pw z κ N ⨾ iter 0 (step pw z κ N) es.length) s |> fun t => run ((finish N).code 0) t 41 = _
    rw [run_seq]
    have h := ih v _ _ ready (fun i hi => hl i (by simp [hi])) (by simp at hn ⊢;omega)
    simpa [v,scan,run_seq,ho,Prog.encodeTuple_cons,List.append_assoc,Bool.or_assoc] using h

end Foundations.Yao.AuthRedScan
