import Definitions.Def_Foundations_EncryptThenSignProtected

/-! # Sender signcryption for adaptively supplied recipients and public keys
A raw request consists of a framed recipient identity, a framed encryption
key, and the payload. The protected identity always uses the designated
encryption key. Other recipients use their adversarially supplied public key.
The continuation retains the identity across encryption and the ciphertext
across signing. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace Foundations.EncryptThenSignRecipients
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange EncryptThenSignChannel
open SignatureExchangeDriver (W Ports Law)
def parse (B : ℕ) (q : W) : W × W × W :=
  let a:=scan (cap B) q
  let b:=scan (cap B) a.2
  (a.1,b.1,b.2)
def pk (g : Config) (rid provided : W) := if rid=g.rid then g.pk else provided
def args (g : Config) (r : W × W × W) := encodeTuple [PKE.paramsWord g.p,pk g r.1 r.2.1,encodeTuple [r.2.2,g.sid]]
def query (rid k msg : W) := MultiTapeTM.frame rid ++ MultiTapeTM.frame k ++ msg
theorem canonical (B : ℕ) (rid k msg : W) (hr : rid.length<cap B) (hk : k.length<cap B) :
    parse B (query rid k msg)=(rid,k,msg) := by simp [parse,query,List.append_assoc,scan_frame,hr,hk]
theorem bounds (B : ℕ) (q : W) : (parse B q).1.length≤q.length ∧ (parse B q).2.1.length≤q.length ∧
    (parse B q).2.2.length≤q.length := by
  have a:=scan_length (cap B) q;have b:=scan_length (cap B) (scan (cap B) q).2
  exact ⟨a.1,b.1.trans a.2,b.2.trans a.2⟩

def layout (B : ℕ) (g : Config) : Move (cap B) :=
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 4 3 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 5 3 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 6 g.rid).seq <| (Move.equal 4 6 7).seq <|
  (Move.choose 7 ((Move.clear 5).seq (Move.literal 5 g.pk)) (Move.copy 5 5)).seq <|
  (Move.literal 9 g.sid).seq <| (Move.literal 10 (PKE.paramsWord g.p)).seq <|
  (Move.write 11 3 (by decide)).seq <| (Move.write 11 9 (by decide)).seq <|
  (Move.write 12 10 (by decide)).seq <| (Move.write 12 5 (by decide)).seq <|
  (Move.write 12 11 (by decide)).seq <| (Move.write 1 12 (by decide)).seq (Move.write 1 4 (by decide))

theorem layoutLaw (g : Config) (T R : ℕ) (q : W) (hq : q.length≤T) :
    let B:=scale g T R
    (router (layout B g).block).run (encodeTuple [[],q])=
      PMF.pure (encodeTuple [args g (parse B q),(parse B q).1]) := by
  let B:=scale g T R
  let r:=parse B q
  have sz:=bounds B q
  have ep (w : W) : peel (false::MultiTapeTM.frame w)=([],MultiTapeTM.frame w) := rfl
  have l1:=(scan_length (cap B) q)
  have l2:=(scan_length (cap B) (scan (cap B) q).2)
  dsimp only
  by_cases eq : (scan (cap B) q).1=g.rid <;>
    rw [run_move] <;>
    simp [layout,Move.read,Move.seq,Move.literal,Move.write,Move.softRead,Move.clear,Move.equal,Move.choose,Move.copy,
      inputStore,ep,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,
      parse,args,pk,hd,B] at * <;> simp_all [scale,cap] <;> omega

def finish (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 6 3).seq <| (Move.write 5 3 (by decide)).seq <| (Move.write 5 4 (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq (Move.write 1 6 (by decide))
theorem finishLaw (B : ℕ) (rid c : W) (hr : rid.length≤B) (hc : c.length≤B) :
    (router (finish B).block).run (encodeTuple [c,rid])=
    PMF.pure (encodeTuple [encodeTuple [c,rid],c]) := by
  rw [run_move] <;> simp [finish,Move.read,Move.seq,Move.write,Move.copy,inputStore,encodeTuple_cons,
    encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

noncomputable def prep (g : Config) (B : ℕ) :=
  Carry.carry (router (layout B g).block) (cipher g) (router (finish B).block) (cap B)
noncomputable def encrypt (g : Config) (r : W × W × W) :=
  PKE.enc g.p g.I (pk g r.1 r.2.1) (encodeTuple [r.2.2,g.sid])
theorem enc (g : Config) (r : W × W × W) : (cipher g).run (args g r)=encrypt g r := by
  rw [cipher,RevocationTree.Call.single_run,encrypt,PKE.enc,Glue.out1_eq_map _ _ rfl];rfl
def pair (rid c : W) := (encodeTuple [c,rid],c)
theorem prepLaw (g : Config) (T R : ℕ) (q : W) (hq : q.length≤T) :
    let B:=scale g T R
    let r:=parse B q
    (prep g B).run (encodeTuple [[],q])=
      ((encrypt g r).map (pair r.1)).map (fun x => encodeTuple [x.1,x.2]) := by
  let B:=scale g T R
  let r:=parse B q
  dsimp only
  have z:=bounds B q
  have wide : (MultiTapeTM.frame (args g r)++encodeTuple [r.1]).length≤cap B := by
    have p : (pk g r.1 r.2.1).length≤g.pk.length+q.length := by unfold pk;split <;> change _≤_ <;> first | exact Nat.le_add_right .. | exact (z.2.1.trans (Nat.le_add_left ..))
    change r.1.length≤_ ∧ r.2.1.length≤_ ∧ r.2.2.length≤_ at z
    simp [args,encodeTuple_cons,encodeTuple_nil,B,cap,scale];omega
  have h:=Carry.run_carry_tuple (router (layout B g).block) (cipher g) (router (finish B).block) (cap B) _ (args g r) [r.1] (layoutLaw g T R q hq) wide
  change (Carry.carry _ _ _ _).run _=((encrypt g r).map (pair r.1)).map _
  rw [h,enc,PMF.map_comp,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support;intro c hc
  have cl:=ElGamalM.length_le_time_of_mem (cipher g) (args g r) c (by rwa [enc])
  exact finishLaw B r.1 c (z.1.trans (hq.trans (by unfold B scale;omega))) (by unfold B scale;omega)
end Foundations.EncryptThenSignRecipients
