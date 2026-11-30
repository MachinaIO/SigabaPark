import Definitions.Def_Foundations_RevocationTreeReceiverPrep

/-! # Compiled subset-cover receiver
The public revocation set determines the depth of the matching key slot.
All slot values are input data. The input is a tuple of the transmitted
header, the device's packed path keys, and the transmitted body. The result is
empty on revocation and one framed plaintext on successful selection. -/
namespace Foundations.RevocationTree.Device
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM

def pathKeys (keys : Word → Word) (pre : Word) : Word → Word
  | [] => keys pre
  | b :: bs => keys pre ++ pathKeys keys (pre ++ [b]) bs

theorem pathKeys_length (keys : Word → Word) (w : ℕ) (hw : ∀ u, (keys u).length = w)
    (pre a : Word) : (pathKeys keys pre a).length = (a.length+1)*w := by
  induction a generalizing pre with
  | nil => simp [pathKeys,hw]
  | cons b a ih => simp [pathKeys,ih,hw,Nat.succ_mul]; ring

theorem pathKeys_slot (keys : Word → Word) (w : ℕ) (hw : ∀ u, (keys u).length = w)
    (pre a u : Word) (hp : u <+: a) :
    ((pathKeys keys pre a).drop (u.length*w)).take w = keys (pre ++ u) := by
  induction a generalizing pre u with
  | nil =>
    have : u = [] := by simpa using hp
    subst u
    simp [pathKeys,List.take_of_length_le (hw pre).le]
  | cons b a ih =>
    cases u with
    | nil => simp [pathKeys, List.take_append_of_le_length (hw pre).ge,
                   List.take_of_length_le (hw pre).le]
    | cons c u =>
      obtain ⟨rfl,hprefix⟩ := List.cons_prefix_cons.mp hp
      rw [pathKeys,List.length_cons,Nat.succ_mul,Nat.add_comm (u.length*w) w,
        ← hw pre, List.drop_length_add_append]
      simpa [hw, List.append_assoc] using ih (pre ++ [c]) u hprefix

def bound (a : Word) (n h : ℕ) (p : Cipher.Params) (I J : Impl Cipher.sig) :=
  32 * (Receiver.inputBound (Receiver.fieldBound h I) n + (a.length+1)*p.keyLen +
    Receiver.fieldBound h I + Calls.openBound p I J + (J.machine Cipher.Alg.enc).time + 2)

def input (keys : Word → Word) (a : Word) (ct : Ciphertext) : Word :=
  encodeTuple [Receiver.entries ct.1,pathKeys keys [] a,ct.2]

def output : Option Word → Word
  | none => []
  | some m => encodeTuple [m]

noncomputable def frameM (N : ℕ) : Machine := pM (frmL 41 N [0]) N

theorem frame_run (N : ℕ) (m : Word) (hl : m.length ≤ N) :
    (frameM N).run m = PMF.pure (encodeTuple [m]) := by
  rw [frameM,run_pM _ (lf_frmL ..) (cf_frmL ..) _ _ hl,run_frmL _ _ _ _
    (by decide) (by decide) (by simpa [inputStore] using hl)]
  simp [inputStore]

def frameCost (N : ℕ) := KM*(6*N+4)^2

theorem frame_cost (N : ℕ) : (frameM N).cost ≤ frameCost N := by
  apply (cost_pM_le _ (lf_frmL 41 N [0]) N).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [pcount_frmL]
  omega

def select (h : ℕ) (f : Leaf h → Bool) (a : Word) :=
  (cover h f).find? (fun u => decide (u <+: a))

noncomputable def machine (h : ℕ) (f : Leaf h → Bool) (a : Word) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) : Machine :=
  match select h f a with
  | none => wordMP []
  | some u =>
    let n := (cover h f).length
    let N := bound a n h p I J
    let S := Receiver.machine a (Receiver.fieldBound h I) n
    let P := Prep.machine (Cipher.paramsWord p) p.keyLen u.length N
    let D := Call.openM q I J (Calls.openBound p I J)
    (Carry.onFirst S N).andThenLin (P.andThenLin (D.andThenLin (frameM D.time)))

def costBound (h n : ℕ) (a : Word) (p q : Cipher.Params) (I J : Impl Cipher.sig) :=
  let N := bound a n h p I J
  let D := Call.openCost q I J (Calls.openBound p I J)
  let miss := (KM + 6*3^42*65*241)*3^2
  miss + 500000*(Carry.onFirstFactor N*Receiver.costBound a.length (Receiver.fieldBound h I) n)*
    (500000*Prep.bound (Cipher.paramsWord p).length p.keyLen h N*(500000*D*frameCost D))

theorem machine_cost (h : ℕ) (f : Leaf h → Bool) (a : Word) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) :
    (machine h f a p q I J).cost ≤ costBound h (cover h f).length a p q I J := by
  unfold machine
  split
  · exact (cost_wordMP []).trans (Nat.le_add_right ..)
  next u hs =>
    have hd := Receiver.cover_depth h f u (List.mem_of_find?_eq_some hs)
    let n := (cover h f).length
    let N := bound a n h p I J
    let D := Call.openM q I J (Calls.openBound p I J)
    let dc := Call.openCost q I J (Calls.openBound p I J)
    have hc : D.cost ≤ dc := Call.open_cost ..
    have ht : D.time ≤ dc := (Calls.time_le_cost D).trans hc
    have hp : Prep.bound (Cipher.paramsWord p).length p.keyLen u.length N ≤
        Prep.bound (Cipher.paramsWord p).length p.keyLen h N := by
      unfold Prep.bound
      gcongr
    have hf' : frameCost D.time ≤ frameCost dc := by unfold frameCost; gcongr
    apply LE.le.trans _ (Nat.le_add_left ..)
    refine (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
      ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (Receiver.machine_cost ..)))) ?_)
    refine (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
      ((Prep.cost ..).trans hp)) ?_)
    exact (Machine.cost_andThenLin_le_mul ..).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) ((frame_cost _).trans hf'))

theorem machine_run (h : ℕ) (f : Leaf h → Bool) (a : Word) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) (keys : Word → Word) (hw : ∀ u, (keys u).length = p.keyLen)
    (m : Word) (ct : Ciphertext) (hc : ct ∈ (encrypt h f p q I J keys m).support) :
    (machine h f a p q I J).run (input keys a ct) =
      (decrypt a p q I J keys ct).map output := by
  obtain ⟨k,_,hs⟩ := (PMF.mem_support_bind_iff ..).mp hc
  obtain ⟨hdr,hhead,hs'⟩ := (PMF.mem_support_bind_iff ..).mp hs
  obtain ⟨body,hbody,rfl⟩ := (PMF.mem_support_map_iff ..).mp hs'
  have hb := Calls.enc_size q J k m body hbody
  obtain ⟨labels,wrapped⟩ := wrap_support p I keys k _ hdr hhead
  let n := (cover h f).length
  let B := Receiver.fieldBound h I
  let N := bound a n h p I J
  let ring := pathKeys keys [] a
  have hfield (z : Word × Word) (hz : z ∈ hdr) : z.1.length < B ∧ z.2.length < B := by
    have hz' : z.1 ∈ cover h f := labels ▸ List.mem_map_of_mem (f := Prod.fst) hz
    exact ⟨Nat.lt_succ_of_le ((Receiver.cover_depth h f z.1 hz').trans (Nat.le_max_left ..)),
      Nat.lt_succ_of_le ((Calls.enc_size _ _ _ _ _ (wrapped z hz)).trans (Nat.le_max_right ..))⟩
  have lh : hdr.length = n := by simpa [n] using congrArg List.length labels
  have he := Receiver.entries_bound B hdr hfield
  rw [lh] at he
  dsimp only [B] at he
  have hr : ring.length = (a.length+1)*p.keyLen := pathKeys_length keys p.keyLen hw [] a
  have sf : select h f a = (hdr.find? fun z => decide (z.1 <+: a)).map Prod.fst := by
    unfold select
    rw [← labels,List.find?_map]
    rfl
  unfold machine decrypt
  rw [sf]
  cases hit : hdr.find? (fun z => decide (z.1 <+: a)) with
  | none => simp [input,run_wordMP,output,PMF.pure_map]
  | some z =>
    obtain ⟨u,c⟩ := z
    have hz := List.mem_of_find?_eq_some hit
    have hbound := hfield (u,c) hz
    change u.length < B ∧ c.length < B at hbound
    have hcl := Calls.enc_size _ _ _ _ _ (wrapped (u,c) hz)
    change c.length ≤ _ at hcl
    have hp : u <+: a := by
      obtain ⟨hpred,_⟩ := List.find?_eq_some_iff_append.mp hit
      simpa using hpred
    have slot : (ring.drop (u.length*p.keyLen)).take p.keyLen = keys u := by
      simpa [ring] using pathKeys_slot keys p.keyLen hw [] a u hp
    have hin : (encodeTuple [Receiver.entries hdr,ring,body]).length ≤ N := by
      simp [encodeTuple_cons,encodeTuple_nil,length_frame,N,bound,hr]; omega
    have hhit : (encodeTuple [u,c]).length < N := by
      simp [encodeTuple_cons,encodeTuple_nil,length_frame,N,bound]; dsimp [B] at hbound; omega
    have hprep : (encodeTuple [encodeTuple [u,c],ring,body]).length ≤ N := by
      simp [encodeTuple_cons,encodeTuple_nil,length_frame,N,bound,hr]; dsimp [B] at hbound; omega
    have hreq : (Call.request p (keys u) c body).length ≤ Calls.openBound p I J := by
      simp [Call.request,Calls.openBound,encodeTuple_cons,encodeTuple_nil,length_frame,hw]; omega
    have hcapi : (encodeTuple [Cipher.paramsWord p,keys u,c]).length ≤ N := by
      simp [encodeTuple_cons,encodeTuple_nil,length_frame,hw,N,bound,Calls.openBound]; omega
    have hmid : 2*(I.machine Cipher.Alg.dec).time+2*body.length+2 ≤ Calls.openBound p I J := by
      unfold Calls.openBound; omega
    let D := Call.openM q I J (Calls.openBound p I J)
    change ((Carry.onFirst (Receiver.machine a B n) N).andThenLin
      ((Prep.machine (Cipher.paramsWord p) p.keyLen u.length N).andThenLin
        (D.andThenLin (frameM D.time)))).run (encodeTuple [Receiver.entries hdr,ring,body]) = _
    rw [Machine.run_andThenLin,encodeTuple_cons,Carry.run_onFirst _ N (Receiver.entries hdr)
      (encodeTuple [ring,body]) (by simpa only [encodeTuple_cons] using hin),
      Receiver.machine_run a B n hdr lh.le hfield,hit,PMF.pure_map,PMF.pure_bind]
    change ((Prep.machine (Cipher.paramsWord p) p.keyLen u.length N).andThenLin
      (D.andThenLin (frameM D.time))).run (encodeTuple [encodeTuple [u,c],ring,body]) = _
    rw [Machine.run_andThenLin,Prep.run_machine p u.length N u c ring body _ slot hhit hprep hcapi,
      PMF.pure_bind,Machine.run_andThenLin]
    have finish (z : Word) (hz : z ∈ (D.run (Call.request p (keys u) c body)).support) :
        (frameM D.time).run z = PMF.pure (encodeTuple [z]) :=
      frame_run D.time z (ElGamalM.length_le_time_of_mem D _ z hz)
    rw [Probability.PMF.bind_congr_on_support _ _ _ finish,
      show ((D.run (Call.request p (keys u) c body)).bind fun z => PMF.pure (encodeTuple [z])) = _ from PMF.bind_pure_comp (fun z => encodeTuple [z]) _,
      show D.run _ = _ from Call.open_run p q I J (keys u) c body _ hreq hmid]
    simp [PMF.map_bind,PMF.map_comp,Function.comp_def,output]

end Foundations.RevocationTree.Device
