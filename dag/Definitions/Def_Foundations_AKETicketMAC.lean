import Definitions.Def_Foundations_AKEClockDomains

/-! # OnlineTTP issuance and fresh ticket verification in the MAC game
Each issuer ciphertext is authenticated through the challenger's signing
oracle under the recipient key. The signer's journal records the peer,
both nonces, and ciphertext inside the authenticated word together with
the actual tag. If a submitted pair is fresh, successful ticket decoding
has probability at most that of the terminal MAC check on that same pair.
The MAC domain must cover every length through macBound g A.time n.
-/
namespace Foundations.AKETicketMAC
open SigabaNeo Cslib AKEPartner AKEOnlineTickets AKEClockDomains
abbrev Journal := List (W × W)
abbrev Sign := Fin 1 × W → StateT Journal PMF W

theorem domain (g : Scheme) (A : Machine 7) (n : ℕ)
    (cover : Covers g.mac.msgLens (macBound g A.time n)) (peer p q c : W)
    (hp : peer.length≤A.time) (hn : p.length≤n) (hm : q.length≤n)
    (hc : c.length≤max A.time (g.E.machine Cipher.Alg.enc).time) :
    MAC.IsMsg g.mac (message peer p q c) := by
  apply cover
  simp [message,macBound,GGM.length_encodeTuple'];omega

noncomputable def issueAt (g : Scheme) (sign : Sign) (encKey k peer p q : W) (log : Journal) :=
  (Cipher.enc g.cipher g.E encKey k).bind fun c =>
    (sign (0,message peer p q c) log).map fun z => ((⟨c,z.1⟩ : Ticket),z.2)

theorem issuing (g : Scheme) (A : Machine 7) (n : ℕ)
    (cover : Covers g.mac.msgLens (macBound g A.time n)) (u : Keys) (k peer p q : W)
    (hp : peer.length≤A.time) (hn : p.length≤n) (hm : q.length≤n) (log : Journal) :
    issueAt g (MAC.signOracle g.mac g.M u.auth) u.enc k peer p q log=
      (issue g u k peer p q).map (fun t => (t,log++[(message peer p q t.cipher,t.tag)])) := by
  unfold issueAt issue
  rw [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  have fits := domain g A n cover peer p q c hp hn hm
    ((ElGamalR.length_out1_le g.E Cipher.Alg.enc _ _ c hc).trans (Nat.le_max_right ..))
  simp [MAC.signOracle,fits,PMF.map_comp,Function.comp_def]

theorem fresh_check (g : Scheme) (A : Machine 7) (n : ℕ)
    (cover : Covers g.mac.msgLens (macBound g A.time n)) (u : Keys) (peer p q : W) (t : Ticket)
    (hp : peer.length≤A.time) (hn : p.length≤n) (hm : q.length≤n) (hc : t.cipher.length≤A.time)
    (log : Journal) (fresh : (message peer p q t.cipher,t.tag)∉log) :
    ((read g u peer p q t).map Option.isSome) true ≤
      MAC.forgeryWins g.mac g.M u.auth log (encodeTuple [message peer p q t.cipher,t.tag]) true := by
  have pair := CPACipher.decodeArgs_encodeTuple [message peer p q t.cipher,t.tag]
  change decodeArgs 2 _=_ at pair
  have fits := domain g A n cover peer p q t.cipher hp hn hm (hc.trans (Nat.le_max_left ..))
  simp only [MAC.forgeryWins,pair,fits,fresh,not_false_eq_true,and_self,ite_true,AKEOnlineTickets.read,PMF.map_bind]
  let D := MAC.accepts g.mac g.M u.auth (message peer p q t.cipher) t.tag
  change (D.bind _) true ≤ D true
  rw [PMF.bind_apply,tsum_fintype,Fintype.sum_bool]
  simp only [Bool.false_eq_true,ite_false,PMF.pure_map,Option.isSome_none,PMF.pure_apply,
    Bool.true_eq_false,ite_false,mul_zero,zero_add,add_zero,ite_true]
  exact mul_le_of_le_one_right (by positivity) (PMF.coe_le_one ..)

end Foundations.AKETicketMAC
