import Definitions.Def_Foundations_MerklePRFCertifier
import Definitions.Def_Foundations_GeneralLamportRedLength
import Definitions.Def_Foundations_SigmaOrClosedChoice
import Definitions.Def_Foundations_FDHNativeRelay

/-! # Adaptive native Merkle signing in both PRF worlds
A fixed root-key pair is split at its public-key width, and only its public
prefix is supplied to the client. The wrapper tests the message width and
performs all PRF lookups, child key derivations and edge signatures on tape. -/
namespace Foundations.MerkleSigningHybrid
open SigabaNeo SigabaNeo.Tape.Prog Cslib MerklePRFCertifier
open Yao.PrepWriter Cascade.PacketRoute GeneralLamport.Native.QueryLength
abbrev W := List Bool
def lens (m : ℕ) := List.replicate m false++[true]
theorem exactLen (m j : ℕ) : short (lens m) j=decide (j=m) := by
  rcases lt_trichotomy j m with h|rfl|h
  · simp [short,lens,List.getD,List.getElem?_append,h,Nat.ne_of_lt h]
  · simp [short,lens,List.getD,List.getElem?_append]
  · have o : 1≤j-m := by omega
    simp [short,lens,List.getD,List.getElem?_append,(show ¬ j < m by omega),Nat.ne_of_gt h,List.getElem?_eq_none (by simpa using o : [true].length≤j-m)]
def checked (B : ℕ) :=
  test 4 0 (cat (lit [true]) (field B 1)) (lit [false])
def request (B m : ℕ) := tuple [cat (framed (field B 1))
    (cat (framed (field B 2)) (framed (field B 3))),GeneralLamport.Native.QueryLength.writer 2 (lens m)]
noncomputable def filt (B m : ℕ) :=
  ShamirRoot.seq (Cascade.PacketRoute.route B [1,2,3] (request B m))
    (Cascade.PacketRoute.route (4*B+10) [1,4] (checked (4*B+10)))
-- The guard can parse longer malformed messages up to the actual adversary clock.
noncomputable def filterM (B N m : ℕ) (M : Machine) :=
  (filt B m).M.andThenLin (SigmaOrClosedChoice.choose 0 (N+1) 1
    ((RSAHashStages.routeN (N+1) [] (.drop 1 .input)).M.andThenLin M)
    (RSAHashStages.routeN 1 [] (.literal [])).M).M

theorem filtLaw (B m : ℕ) (cs msg p : W) (len : (encodeTuple [cs,msg,p]).length≤B) :
    (filt B m).M.run (encodeTuple [cs,msg,p])=PMF.pure
      (if msg.length=m then true::encodeTuple [cs,msg,p] else [false]) := by
  let x:=encodeTuple [cs,msg,p]
  have bounded (v : W) (hv : v∈[cs,msg,p]) : v.length≤B := (field_len _ v hv).trans len
  have h₁:=bounded cs (by simp);have h₂:=bounded msg (by simp);have h₃:=bounded p (by simp)
  have a : (Cascade.PacketRoute.route B [1,2,3] (request B m)).M.run x=PMF.pure (encodeTuple [x,[decide (msg.length=m)]]) := by
    rw [Cascade.PacketRoute.route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl len]
    simp [request,value_tuple,cat,framed,field,slice,GeneralLamport.Native.QueryLength.writer,env,port,GlueP.ld,GlueP.updApp,
      List.take_of_length_le,h₁,h₂,h₃,exactLen,x,encodeTuple_cons,encodeTuple_nil]
  have bound : (encodeTuple [x,[decide (msg.length=m)]]).length≤4*B+10 := by rw [PRFMAC.length_two];change x.length≤B at len;simp;omega
  change (filt B m).M.run x = _
  rw [filt,ShamirRoot.followed _ _ _ _ a,Cascade.PacketRoute.route_run _ _ _ _ (by unfold GlueP.Reserved;decide)
    (by decide) (by decide) rfl bound]
  have hx : x.length≤4*B+10 := by change x.length≤B at len;omega
  by_cases ok : msg.length=m <;>
    simp [checked,test,cat,lit,field,slice,env,port,GlueP.ld,GlueP.updApp,List.take_of_length_le,hx,ok,x] at *

theorem guardLaw (B N m : ℕ) (M : Machine) (cs msg p : W) (len : (encodeTuple [cs,msg,p]).length≤B)
    (exactSize : msg.length=m → (encodeTuple [cs,msg,p]).length=N) :
    (filterM B N m M).run (encodeTuple [cs,msg,p])=if msg.length=m then M.run (encodeTuple [cs,msg,p]) else PMF.pure [] := by
  let x:=encodeTuple [cs,msg,p]
  rw [filterM,Machine.run_andThenLin,filtLaw _ _ _ _ _ len]
  by_cases ok : msg.length=m
  · simp only [ok,ite_true,PMF.pure_bind]
    rw [SigmaOrClosedChoice.run 0 _ 1 _ _ (true::x) true (by simp [x,exactSize ok]) rfl,if_pos rfl,
      Machine.run_andThenLin,RSAHashStages.routeN,RSAHashWires.routing _ _ _ _ (by simp [x,exactSize ok]),PMF.pure_bind]
    rfl
  · simp only [ok,ite_false,PMF.pure_bind]
    rw [SigmaOrClosedChoice.run 0 _ 1 _ _ [false] false rfl rfl]
    change (RSAHashStages.routeN 1 [] (.literal [])).M.run [false]=_
    rw [RSAHashStages.routeN,RSAHashWires.routing 1 [] (.literal []) [false] rfl];rfl

structure Config where
  w : ℕ
  d : ℕ
  l : ℕ
  m : ℕ
  L : ℕ
  root : W
  D : Machine
  S : Machine
  Q : Machine

def input (g : Config) := encodeTuple [g.root.take g.L]
def N (g : Config) := RSAHashStages.bytes (widths g.w g.d g.l g.m)
def B (g : Config) (T : ℕ) := 2*((g.d-1)*(2*g.l+1)+T+g.d*g.w)+3
noncomputable def last (g : Config) (T : ℕ) := filterM (B g T) (N g) g.m
  (certifier g.w g.d g.l g.m g.L g.root g.D g.S g.Q)
noncomputable def attacker (g : Config) (A : Machine 1) :=
  (MerkleRandomPathDriver.attacker g.w g.d g.l (last g A.time) A).fixInput (input g)
def coins (g : Config) (h : W → W) (p : W) := (MerklePrefixOracle.widths g.w g.d).map fun j =>
  h (MerklePrefixOracle.point (g.d*g.w) j p)
noncomputable def atPath (g : Config) (h F : W → W) (m p : W) : PMF W :=
  if m.length=g.m then
    let ks:=(coins g h p).map F
    let path:=splitPath g.w g.d p
    ((RevocationTree.Batch.allCalls g.S (MerkleCertificateBatch.calls g.L m g.root path ks)).bind fun sigs =>
      g.Q.run (encodeTuple (ks.map (List.take g.L)++sigs))).map fun sig => encodeTuple [sig,p]
  else PMF.pure []
noncomputable def sign (g : Config) (h F : W → W) (m : W) :=
  (uniformWord (g.d*g.w)).bind (atPath g h F m)
noncomputable def host (g : Config) (h F : W → W) (q : Fin 1 × W) (s : Unit) :=
  (sign g h F q.2).map fun r => (r,s)
theorem fixed (g : Config) (A : Machine 1) (h F : W → W) (hl : ∀ z : W,z.length=g.d*g.w+1 → (h z).length=g.l)
    (gen : ∀ c : W,c.length=g.l → g.D.run c=PMF.pure (F c))
    (keyWidth : ∀ c : W,c.length=g.l → (F c).length=g.root.length) (x : W) :
    (attacker g A).runWith (PRF.evalOracle (g.d*g.w+1) (fun z => PMF.pure (h z))) x ()=
      A.runWith (host g h F) (input g) () := by
  rw [attacker,Machine.runWith_fixInput,MerkleRandomPathDriver.execution]
  apply FDHNativeRelay.agree_calls
  rintro ⟨o,m⟩ hm;funext u;cases u
  change m.length ≤ A.time at hm
  unfold host sign MerkleRandomPathDriver.signing
  simp only [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support;intro p hp
  have pl:=BitString.length_of_mem_support_uniformList hp
  have each (j : ℕ) := hl _ (MerklePrefixOracle.point_width (g.d*g.w) j p (by omega))
  have rep : MerklePrefixOracle.answers (g.d*g.w) g.l (MerklePrefixDistinguisher.checked (g.d*g.w) h)
      (MerklePrefixOracle.widths g.w g.d) p=encodeTuple (coins g h p) := by
        unfold MerklePrefixOracle.answers coins
        congr 2;funext j
        simp [MerklePrefixDistinguisher.checked,MerklePrefixOracle.point_width _ _ p pl.ge,List.take_of_length_le (each j).le]
  have len : (coins g h p).length=g.d-1 := by simp [coins,MerklePrefixOracle.widths]
  have fit : ∀ c∈coins g h p,c.length=g.l := by intro c hc;obtain ⟨j,_,rfl⟩:=List.mem_map.mp hc;exact each j
  have enc:=Glue.length_encodeTuple_eq _ g.l fit
  rw [rep,last,guardLaw _ _ _ _ _ _ _ (by simp [B,PRFMAC.length_three,enc,len,pl];omega)
    (by intro h;rw [RSAHashStages.enc_len];simp [N,widths,h,pl,enc,len])]
  unfold atPath;by_cases legal : m.length=g.m
  · simp only [legal,ite_true]
    rw [execute _ _ _ _ _ _ _ _ _ legal pl len fit _ _ _ F (fun c hc =>gen c (fit c hc))
      (fun c hc =>keyWidth c (fit c hc)),PMF.map_comp]
  · simp [legal,PMF.pure_map]
end Foundations.MerkleSigningHybrid
