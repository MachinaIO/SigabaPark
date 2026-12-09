import Definitions.Def_Foundations_GeneralLamportExpand
import Definitions.Def_Foundations_GeneralLamportVerifyLaw
import Definitions.Def_Foundations_Cascade_PacketRoute
import Definitions.Def_Foundations_LamportVerU

/-! A variable-size signature is verified by compiling it into a fixed-size
Lamport verification request. Public dummy preimages pad the left of the
candidate and public dummy images pad the corresponding list of targets. -/
namespace Foundations.GeneralLamport.Native.VerifyPack
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP
open Yao.PrepWriter Cascade.PacketRoute

abbrev W := List Bool
def doubled (xs : List W) := xs.flatMap (fun x => [x,x])
def params (w n : ℕ) : Lamport.Params := ⟨0,w,n⟩
def fill (w : ℕ) := List.replicate w false

theorem select_double (ys : List W) :
    Lamport.selectKeys (doubled ys) (List.replicate ys.length false)=ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.length_cons,List.replicate_succ,doubled,List.flatMap_cons,List.cons_append,List.nil_append]
    rw [LamportSelect.select_cons]
    simpa [doubled] using congrArg (y::·) ih

theorem backend (w : ℕ) (f : W → W) (ts : List W) (σ : W) :
    Lamport.Accepts w f (doubled ts) (List.replicate ts.length false) σ ↔ Native.Accepts w f ts σ := by
  rw [Lamport.accepts_iff (params w ts.length) _ _ _ _ _ (by simp [params])]
  have ht : Lamport.targets (params w ts.length) (doubled ts) (List.replicate ts.length false)=ts := by
    convert select_double ts using 1
    simp [Lamport.targets,Lamport.selectKeys,params]
  rw [ht]
  constructor
  · rintro ⟨ss,hd,hw,he⟩;exact ⟨ss,(Lamport.decodeArgs_spec hd).symm,hw,he⟩
  · rintro ⟨ss,rfl,hw,he⟩
    have h := congrArg List.length he
    simp only [List.length_map] at h
    exact ⟨ss,h ▸ Lamport.decodeArgs_encodeTuple ss,hw,he⟩

def missing : List Bool → ℕ
  | [] => 0
  | b::bs => if b then missing bs else missing bs+1

theorem slots (bs : List Bool) (ys : List W) (h : bs.length=ys.length) :
    missing bs+(select bs ys).length=bs.length := by
  induction bs generalizing ys with
  | nil => rfl
  | cons b bs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have ht := ih ys (by simpa using h)
      cases b <;> simp [select,missing] <;> omega

def targets (f0 : W) (bs : List Bool) (ys : List W) := List.replicate (missing bs) f0 ++ select bs ys
def candidate (z : W) (bs σ : W) := encodeTuple (List.replicate (missing bs) z) ++ σ

theorem accepts (w : ℕ) (f : W → W) (ys : List W) (bs σ : W) (h : bs.length=ys.length) :
    Lamport.Accepts w f (doubled (targets (f (fill w)) bs ys)) (List.replicate bs.length false)
      (candidate (fill w) bs σ) ↔ Native.Accepts w f (select bs ys) σ := by
  have hl : (targets (f (fill w)) bs ys).length=bs.length := by simp [targets,slots bs ys h]
  rw [← hl,backend]
  exact padded_iff _ _ _ _ _ (by simp [fill]) _

def zeros (v : W) (off : ℕ) : ℕ → Writer
  | 0 => lit []
  | n+1 => cat (test 1 off (lit []) (lit v)) (zeros v (off+1) n)

def picks (w off : ℕ) : ℕ → Writer
  | 0 => lit []
  | n+1 =>
    let x := slice 2 (off*(2*w+1)) (2*w+1)
    cat (test 1 off (cat x x) (lit [])) (picks w (off+1) n)

theorem zeros_value (v : W) (e : Env) (bs : W) (off : ℕ) (h : (e 1).drop off=bs) :
    (zeros v off bs.length).value e=(List.replicate (missing bs) v).flatten := by
  induction bs generalizing off with
  | nil => rfl
  | cons b bs ih =>
    have ht : (e 1).drop (off+1)=bs := by rw [← List.drop_drop,h];rfl
    simp only [List.length_cons,zeros,cat,test,h,hd_cons,lit]
    rw [ih _ ht];cases b <;> simp [missing,List.replicate_succ]

theorem picks_value (w : ℕ) (e : Env) (bs : W) (ys : List W) (off : ℕ)
    (h : (e 1).drop off=bs) (hy : (e 2).drop (off*(2*w+1))=encodeTuple ys)
    (hl : bs.length=ys.length) (hw : ∀ y∈ys,y.length=w) :
    (picks w off bs.length).value e=encodeTuple (doubled (select bs ys)) := by
  induction bs generalizing off ys with
  | nil => rfl
  | cons b bs ih =>
    obtain _|⟨y,ys⟩ := ys
    · simp at hl
    have ht : (e 1).drop (off+1)=bs := by rw [← List.drop_drop,h];rfl
    have hf : (MultiTapeTM.frame y).length=2*w+1 := by rw [length_frame,hw y (.head ..)]
    have ht' : (e 2).drop ((off+1)*(2*w+1))=encodeTuple ys := by
      rw [Nat.succ_mul,← List.drop_drop,hy,encodeTuple_cons,← hf,List.drop_left]
    have hp : ((e 2).drop (off*(2*w+1))).take (2*w+1)=MultiTapeTM.frame y := by
      rw [hy,encodeTuple_cons,← hf,List.take_left]
    simp only [List.length_cons,picks,cat,test,h,hd_cons,slice,hp,lit]
    rw [ih ys _ ht ht' (by simpa using hl) (fun z hz => hw z (.tail _ hz))]
    cases b <;> simp [select,doubled,encodeTuple_cons,List.append_assoc]

theorem repeat_frame (v : W) (k : ℕ) :
    (List.replicate k (MultiTapeTM.frame v)).flatten = encodeTuple (List.replicate k v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,encodeTuple_cons,ih]

theorem repeat_two (v : W) (k : ℕ) :
    (List.replicate k (MultiTapeTM.frame v ++ MultiTapeTM.frame v)).flatten =
      encodeTuple (doubled (List.replicate k v)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,doubled,encodeTuple_cons,List.append_assoc] at ih ⊢;rw [ih]

def writer (L w n : ℕ) (f0 : W) := tuple [lit (Lamport.sigPw (params w n)),
  cat (zeros (MultiTapeTM.frame f0 ++ MultiTapeTM.frame f0) 0 n) (picks w 0 n),
  lit (List.replicate n false),cat (zeros (MultiTapeTM.frame (fill w)) 0 n) (field L 3)]

noncomputable def machine (L w n : ℕ) (f0 : W) := route L [1,2,3] (writer L w n f0)

theorem machine_run (L w : ℕ) (f0 : W) (bs : W) (ys : List W) (σ : W)
    (hl : bs.length=ys.length) (hw : ∀ y∈ys,y.length=w)
    (hL : (encodeTuple [bs,encodeTuple ys,σ]).length≤L) :
    (machine L w bs.length f0).M.run (encodeTuple [bs,encodeTuple ys,σ]) =
    PMF.pure (encodeTuple [Lamport.sigPw (params w bs.length),encodeTuple (doubled (targets f0 bs ys)),
      List.replicate bs.length false,candidate (fill w) bs σ]) := by
  rw [machine,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hL]
  let e := env (ld ([1,2,3] : List (Fin 42)) [bs,encodeTuple ys,σ])
  have hb : (e 1).drop 0=bs := by simp [e,env,port,ld,updApp]
  have hy : (e 2).drop (0*(2*w+1))=encodeTuple ys := by simp [e,env,port,ld,updApp]
  have hs : (field L 3).value e=σ := by
    have hσ := (field_len _ σ (by simp : σ∈[bs,encodeTuple ys,σ])).trans hL
    simp [field,slice,e,env,port,ld,updApp,List.take_of_length_le hσ]
  change PMF.pure ((writer L w bs.length f0).value e)=_
  simp only [writer,value_tuple,List.map_cons,List.map_nil,lit,cat]
  rw [zeros_value _ e bs 0 hb,zeros_value _ e bs 0 hb,picks_value w e bs ys 0 hb hy hl hw,
    repeat_frame,repeat_two,hs]
  simp [candidate,targets,doubled,List.flatMap_append,RevocationTree.Batch.encode_append]

end Foundations.GeneralLamport.Native.VerifyPack
