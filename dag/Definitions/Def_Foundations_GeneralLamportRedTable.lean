import Definitions.Def_Foundations_GeneralLamportRedHandlerLaw

/-! Build the private and public tables from the PRF machine's raw reply
stream. Fixed-width slicing supports zero-width blocks as well. The public
one-way evaluator is shared across entries. -/
namespace Foundations.GeneralLamport.Native.RedTable
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM GlueP GGMHM
open Cascade.PacketRoute ShamirRoot Yao.PrepWriter
abbrev W := List Bool

def frameP (w : ℕ) : Prog 42 := mvL 1 0 w ⨾ frmN 41 1 w
def framesP (w n : ℕ) := rep 41 (frameP w) n
theorem flags (w n : ℕ) : (framesP w n).LoopFree ∧ (framesP w n).CoinFree :=
  by
    have fl : (frameP w).LoopFree := ⟨lf_mvL ..,lf_frmN ..⟩
    have fc : (frameP w).CoinFree := Bool.and_eq_true_iff.mpr ⟨cf_mvL ..,cf_frmN ..⟩
    exact ⟨lf_rep _ fl _,cf_rep _ fc _⟩

theorem frames_run (w : ℕ) (xs : List W) (s : Store 42) (h : s 0=xs.flatten)
    (h1 : s 1=[]) (hw : ∀ x∈xs,x.length=w) :
    run (framesP w xs.length) s 41=s 41++encodeTuple xs := by
  induction xs generalizing s with
  | nil => simp [framesP,rep,run_nop,encodeTuple_nil]
  | cons x xs ih =>
    have hx := hw x (.head ..)
    have hh : s 0=x++xs.flatten := h
    have tk : (s 0).take w=x := by rw [hh,← hx,List.take_left]
    have dr : (s 0).drop w=xs.flatten := by rw [hh,← hx,List.drop_left]
    simp only [List.length_cons,framesP,rep,frameP,run_seq,run_mvL (by decide : (1:Fin 42)≠0),tk,dr,h1,List.nil_append]
    rw [run_frmN (by decide : (41:Fin 42)≠1) _ _ (by simp [hx])]
    rw [show rep 41 (mvL 1 0 w ⨾ frmN 41 1 w) xs.length=framesP w xs.length from rfl,ih _ (by simp) (by simp)
      (fun z hz => hw z (.tail _ hz))]
    simp [encodeTuple_cons,List.append_assoc]

noncomputable def frames (w n : ℕ) : Stage := ⟨pM (framesP w n) (w*n),
  KM*(w*n+(n*((2*w+1)+(5*w+2))+1)+1)^2,by
    simpa [framesP,frameP,pcount_rep,pcount,pcount_mvL,pcount_frmN] using cost_pM_le _ (flags w n).1 (w*n)⟩

theorem frames_law (w n : ℕ) (xs : List W) (hl : xs.length=n) (hw : ∀ x∈xs,x.length=w) :
    (frames w n).M.run xs.flatten=PMF.pure (encodeTuple xs) := by
  have size : xs.flatten.length=w*n := by
    subst n
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp [Nat.mul_succ,hw x (.head ..),ih (fun z hz => hw z (.tail _ hz)),Nat.add_comm]
  rw [frames,run_pM_law _ (flags w n).1 _ _ size.le,law_eq_run_of_coinFree _ (flags w n).2,PMF.pure_map]
  subst n;rw [frames_run _ _ _ rfl rfl hw];rfl

def width (a : Config) := a.ids.length*(2*a.p.outLen+1)
noncomputable def duplicate (a : Config) : Stage :=
  let T := width a
  let P := (.prim (.copy 1 0) ⨾ frmL 41 T [0,1] : Prog 42)
  ⟨pM P T,KM*(T+1+(2*(5*T+2)+1)+1)^2,by
    simpa [P,pcount,pcount_frmL,Nat.add_assoc] using cost_pM_le P (show P.LoopFree from ⟨trivial,lf_frmL ..⟩) T⟩
theorem dup_run (a : Config) (s : W) (hs : s.length=width a) :
    (duplicate a).M.run s=PMF.pure (encodeTuple [s,s]) := by
  let P : Prog 42 := .prim (.copy 1 0) ⨾ frmL 41 (width a) [0,1]
  have lf : P.LoopFree := ⟨trivial,lf_frmL ..⟩
  have cf : P.CoinFree := Bool.and_eq_true_iff.mpr ⟨rfl,cf_frmL ..⟩
  change (pM P _).run s=_
  rw [run_pM _ lf cf _ _ hs.le]
  simp only [P,run_seq,run_prim]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · simp [Prim.apply,inputStore,hs]
    · obtain rfl := List.mem_singleton.mp h
      simp [Prim.apply,inputStore,hs])]
  simp [Prim.apply,inputStore]

noncomputable def enterS (a : Config) : Stage :=
  ⟨enter (owWord a.level a.p.outLen) a.p.outLen a.ids.length (width a),_,enter_cost ..⟩
noncomputable def mapS (a : Config) : Stage :=
  ⟨LamportEntryU.mapper (a.g.machine IterOneWay.Alg.eval) (owWord a.level a.p.outLen) a.p.outLen a.ids.length (width a),
    _,LamportMap.all_cost ..⟩
noncomputable def assemble (a : Config) := route (RedHandler.L a) [1,2]
  (tuple [tuple [lit (Signature.paramsWord a.q),field (RedHandler.L a) 2],field (RedHandler.L a) 1,lit []])
noncomputable def start (a : Config) :=
  seq (frames a.p.outLen a.ids.length) (seq (duplicate a) (seq (enterS a) (seq (mapS a) (assemble a))))

theorem start_run (a : Config) (xs : List W) (hl : xs.length=a.ids.length)
    (hw : ∀ x∈xs,x.length=a.p.outLen) :
    (start a).M.run xs.flatten=PMF.pure (RedHandler.state
      (encodeTuple [Signature.paramsWord a.q,encodeTuple (xs.map a.f)]) (encodeTuple xs) []) := by
  let es := encodeTuple xs
  let ys := encodeTuple (xs.map a.f)
  have he : es.length=width a := by simp [es,width,Glue.length_encodeTuple_eq _ _ hw,hl]
  have hyw : ∀ y∈xs.map a.f,y.length=a.p.outLen := by
    intro y hy;obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy;exact a.images x (hw _ hx)
  have hy : ys.length=width a := by simp [ys,width,Glue.length_encodeTuple_eq _ _ hyw,hl]
  let lp : Lamport.Params := ⟨0,a.p.outLen,0⟩
  have hmap := LamportEntryU.mapper_run lp a.level a.g a.f a.computes a.images es xs a.ids.length (width a) he hl hw
  change (mapS a).M.run (LamportMap.state (owWord a.level a.p.outLen) es xs []) = PMF.pure (encodeTuple [es,ys]) at hmap
  rw [start,followed _ _ _ _ (frames_law _ _ _ hl hw),followed _ _ _ _ (dup_run a es he),
    followed _ _ _ _ (enter_run _ es xs _ _ _ he hl hw),followed _ _ _ _ hmap]
  have hL : (encodeTuple [es,ys]).length≤RedHandler.L a := by simp [PRFMAC.length_two,he,hy,RedHandler.L,width];omega
  rw [assemble,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hL]
  have h1 := (field_len _ es (by simp : es∈[es,ys])).trans hL
  have h2 := (field_len _ ys (by simp : ys∈[es,ys])).trans hL
  simp [value_tuple,lit,field,slice,env,port,ld,updApp,List.take_of_length_le,h1,h2,RedHandler.state,es,ys] at *

end Foundations.GeneralLamport.Native.RedTable
