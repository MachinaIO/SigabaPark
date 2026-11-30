import Definitions.Def_Foundations_MerkleLeafPorts
import Definitions.Def_Foundations_RevocationTreeCipherCall
import Definitions.Def_Foundations_PKE

/-! # Raw adaptive protected encrypt-then-sign channel
A local encryption machine binds the sender identity inside the plaintext.
The external signer receives the ciphertext and recipient identity, while the
private tape retains the ciphertext to assemble the answer. -/
namespace Foundations.EncryptThenSignChannel
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange SignatureExchangeDriver

def input (B : ℕ) (pw pk sid : W) : Move (cap B) :=
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 4 sid).seq <| (Move.literal 5 pw).seq <| (Move.literal 6 pk).seq <|
  (Move.write 7 3 (by decide)).seq <| (Move.write 7 4 (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq <| (Move.write 1 6 (by decide)).seq (Move.write 1 7 (by decide))

def keep (B : ℕ) (rid : W) : Move (cap B) :=
  (Move.copy 5 0).seq <| (Move.literal 3 rid).seq <| (Move.write 4 0 (by decide)).seq <|
  (Move.write 4 3 (by decide)).seq <| (Move.write 1 4 (by decide)).seq (Move.write 1 5 (by decide))

theorem inputLaw (B : ℕ) (pw pk sid m : W) (hp : pw.length≤B) (hk : pk.length≤B)
    (hs : sid.length≤B) (hm : m.length≤B) :
    (router (input B pw pk sid).block).run (encodeTuple [[],m]) =
    PMF.pure (encodeTuple [pw,pk,encodeTuple [m,sid]]) := by
  have empty (m : W) : peel (false :: MultiTapeTM.frame m)=([],MultiTapeTM.frame m) := rfl
  rw [run_move] <;> simp [empty,input,Move.seq,Move.read,Move.literal,Move.write,inputStore,cap,
    encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc] <;> try omega

theorem keepLaw (B : ℕ) (rid c : W) (hr : rid.length≤B) (hc : c.length≤B) :
    (router (keep B rid).block).run c=PMF.pure (encodeTuple [encodeTuple [c,rid],c]) := by
  rw [run_move] <;> simp [keep,Move.copy,Move.seq,Move.literal,Move.write,inputStore,cap,
    encodeTuple_cons,encodeTuple_nil,List.append_assoc] <;> try omega

structure Config where
  p : PKE.Params
  I : Impl PKE.sig
  pk : W
  sid : W
  rid : W

noncomputable def cipher (g : Config) := RevocationTree.Call.single (g.I.machine PKE.Alg.enc)
noncomputable def encrypt (g : Config) (m : W) := PKE.enc g.p g.I g.pk (encodeTuple [m,g.sid])
theorem encLaw (g : Config) (m : W) :
    (cipher g).run (encodeTuple [PKE.paramsWord g.p,g.pk,encodeTuple [m,g.sid]])=encrypt g m := by
  rw [cipher,RevocationTree.Call.single_run,encrypt,PKE.enc,Glue.out1_eq_map _ _ rfl]

theorem length_enc (g : Config) (m c : W) (hc : c∈(encrypt g m).support) : c.length≤(cipher g).time := by
  rw [←encLaw] at hc;exact ElGamalM.length_le_time_of_mem _ _ _ hc

noncomputable def scale (g : Config) (T R : ℕ) := T+R+(PKE.paramsWord g.p).length+g.pk.length+
  g.sid.length+g.rid.length+(cipher g).time+1
noncomputable def prep (g : Config) (B : ℕ) :=
  (router (input B (PKE.paramsWord g.p) g.pk g.sid).block).andThenLin
    ((cipher g).andThenLin (router (keep B g.rid).block))
def fields (g : Config) (c : W) := (encodeTuple [c,g.rid],c)

theorem prepLaw (g : Config) (T R : ℕ) (q : W) (hq : q.length≤T) :
    (prep g (scale g T R)).run (encodeTuple [[],q])=
      ((encrypt g q).map (fields g)).map (fun x => encodeTuple [x.1,x.2]) := by
  rw [prep,Machine.run_andThenLin,inputLaw,PMF.pure_bind,Machine.run_andThenLin,encLaw,
    PMF.map_comp,←PMF.bind_pure_comp]
  · apply Cslib.Probability.PMF.bind_congr_on_support;intro c hc
    have h:=length_enc g q c hc
    exact keepLaw _ _ _ (by unfold scale;omega) (by unfold scale;omega)
  all_goals unfold scale;omega

noncomputable def ports (g : Config) (T R : ℕ) : Ports :=
  let B:=scale g T R
  ⟨prep g B,router (MerkleLeafPorts.pack B).block,4*B+2,R,4*B+2⟩

noncomputable def laws (g : Config) (T R : ℕ) : Law (ports g T R) T where
  request q := (encrypt g q).map (fields g)
  reply c s := PMF.pure (encodeTuple [c,s])
  first := prepLaw g T R
  saved q hq x hx := by
    obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    have h:=length_enc g q c hc
    change (encodeTuple [c,g.rid]).length≤4*scale g T R+2 ∧ c.length≤4*scale g T R+2
    rw [PRFMAC.length_two];unfold scale;omega
  last q hq x hx a ha := by
    obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    have h:=length_enc g q c hc
    change a.length≤R at ha
    rw [PMF.pure_map];exact MerkleLeafPorts.packLaw _ a c (by unfold scale;omega) (by unfold scale;omega)
  output q hq x hx a ha z hz := by
    obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    have h:=length_enc g q c hc
    obtain rfl : z=encodeTuple [c,a] := by simpa [fields] using hz
    change a.length≤R at ha
    change _≤4*scale g T R+2;rw [PRFMAC.length_two];unfold scale;omega

noncomputable def adapter (g : Config) (A : Machine 1) (R : ℕ) := machine (ports g A.time R) A

theorem execution {σ : Type} (g : Config) (A : Machine 1) (R : ℕ)
    (sign : Fin 1 × W → StateT σ PMF W) (bound : ∀ c s z,z∈(sign (0,encodeTuple [c,g.rid]) s).support →
      z.1.length≤R) (u : σ) (x : W) :
    (adapter g A R).runWith sign x u =
    A.runWith (fun q s => (encrypt g q.2).bind fun c => (sign (0,encodeTuple [c,g.rid]) s).map
      fun z => (encodeTuple [c,z.1],z.2)) x u := by
  rw [adapter,SignatureExchangeDriver.run _ _ (laws g A.time R)]
  congr 1;funext q s
  change (((encrypt g q.2).map (fields g)).bind _) = _
  rw [PMF.bind_map];apply congrArg;funext c
  rw [←PMF.bind_pure_comp];apply Cslib.Probability.PMF.bind_congr_on_support;intro z hz
  change (PMF.pure (encodeTuple [c,z.1.take R])).map _=_
  rw [List.take_of_length_le (bound c s z hz),PMF.pure_map]
  rfl

def prepCost (B M : ℕ) := 500000*(routeK*(B+1)^4)*(500000*M*(routeK*(B+1)^4))
theorem cost (g : Config) (A : Machine 1) (R : ℕ) :
    let B := scale g A.time R
    (adapter g A R).cost≤SignatureExchangeDriver.budget A.time (4*B+2) R (4*B+2)
      (prepCost B (RevocationTree.Call.singleCost (g.I.machine PKE.Alg.enc).cost)) (routeK*(B+1)^4)*A.cost := by
  dsimp only
  let B:=scale g A.time R
  have h : (prep g B).cost≤prepCost B (RevocationTree.Call.singleCost (g.I.machine PKE.Alg.enc).cost) := by
    apply (Machine.cost_andThenLin_le_mul ..).trans
    apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_router _ (by change 44≤100;decide)))
    apply (Machine.cost_andThenLin_le_mul ..).trans
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (RevocationTree.Call.single_cost _))
      (cost_router _ (by change 22≤100;decide))
  have hp := cost_router (MerkleLeafPorts.pack B).block (by change 28≤100;decide)
  apply (SignatureExchangeDriver.cost ..).trans
  apply Nat.mul_le_mul_right
  dsimp only [ports,SignatureExchangeDriver.budget];gcongr
end Foundations.EncryptThenSignChannel
