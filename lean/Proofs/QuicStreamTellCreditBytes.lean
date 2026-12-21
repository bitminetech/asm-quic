import Proofs.QuicStreamTellCreditComplete

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.StreamDropRx (readLE_succ readLE_bound)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten)

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

variable {p : Profile} {b : Buffers} {q : Request} {s : State} {m t : Bytes} {v w : Address}
    {calls : Calls p} {slots : List (Nat × Address)}

def creditBytes (b : Buffers) (m : Bytes) (c : StreamCredit.State) :=
  let m₁ := written m (b.stream+336) c.stream.advertised
  let m₂ := written m₁ (b.stream+48) c.stream.flags
  let m₃ := written m₂ (b.connection+2128) c.connection.advertised
  written m₃ (b.connection+72) c.connection.flags

private theorem readInjective {a n : Nat} (eq : readLE t a n = readLE m a n)
    (i : Nat) (lo : a ≤ i) (hi : i < a+n) : t i = m i := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [readLE_succ,readLE_succ] at eq
    have ht := (t a).toBitVec.isLt
    have hm := (m a).toBitVec.isLt
    change (t a).toNat < 256 at ht
    change (m a).toNat < 256 at hm
    by_cases h : a = i
    · subst i
      exact UInt8.toNat_inj.mp (by omega)
    exact ih (a := a+1) (by omega) (by omega) (by omega)

theorem fromWord (eq : wordAt t v = w) (m : Bytes) {i : Nat}
    (hit : v.toNat ≤ i ∧ i < v.toNat+8) : t i = written m v w i := by
  have words := congrArg BitVec.toNat (eq.trans (wordWritten m v w).symm)
  simp only [wordAt,BitVec.toNat_ofNat] at words
  rw [Nat.mod_eq_of_lt (show readLE t v.toNat 8 < 2^64 from readLE_bound _ _ _),
      Nat.mod_eq_of_lt (show readLE (written m v w) v.toNat 8 < 2^64 from readLE_bound _ _ _)] at words
  exact readInjective words _ hit.1 hit.2

theorem creditWritten {c : StreamCredit.State} (read : Address → Address)
    (eq : ∀ v ∈ StreamCredit.writeAddresses (creditArgs b), read v = wordAt t v)
    (result : StreamCredit.readState read (creditArgs b) = c)
    (outside : ∀ v, (∀ r ∈ StreamCredit.mutableWords (creditKey p b calls q s), ¬r.Contains v) →
      t v.toNat = m v.toNat)
    (high : ∀ i, 2^64 ≤ i → t i = m i) :
    t = creditBytes b m c := by
  have one : wordAt t (b.stream+336) = c.stream.advertised :=
    (eq _ (List.mem_cons_self)).symm.trans (congrArg (fun x => x.stream.advertised) result)
  have two : wordAt t (b.stream+48) = c.stream.flags :=
    (eq _ (List.mem_cons_of_mem _ List.mem_cons_self)).symm.trans (congrArg (fun x => x.stream.flags) result)
  have three : wordAt t (b.connection+2128) = c.connection.advertised :=
    (eq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).symm.trans
      (congrArg (fun x => x.connection.advertised) result)
  have four : wordAt t (b.connection+72) = c.connection.flags :=
    (eq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).symm.trans
      (congrArg (fun x => x.connection.flags) result)
  have miss (m : Bytes) (v w : Address) (i : Nat) (h : ¬(v.toNat ≤ i ∧ i < v.toNat+8)) :
      written m v w i = m i := if_neg h
  funext i
  unfold creditBytes
  by_cases h4 : (b.connection+72).toNat ≤ i ∧ i < (b.connection+72).toNat+8
  · exact fromWord four _ h4
  rw [miss _ _ _ _ h4]
  by_cases h3 : (b.connection+2128).toNat ≤ i ∧ i < (b.connection+2128).toNat+8
  · exact fromWord three _ h3
  rw [miss _ _ _ _ h3]
  by_cases h2 : (b.stream+48).toNat ≤ i ∧ i < (b.stream+48).toNat+8
  · exact fromWord two _ h2
  rw [miss _ _ _ _ h2]
  by_cases h1 : (b.stream+336).toNat ≤ i ∧ i < (b.stream+336).toNat+8
  · exact fromWord one _ h1
  rw [miss _ _ _ _ h1]
  by_cases small : i < 2^64
  · have addr : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    have rest := outside (BitVec.ofNat 64 i) (by
      intro r hr
      simp only [StreamCredit.mutableWords,List.mem_map] at hr
      obtain ⟨v,hv,rfl⟩ := hr
      change v ∈ StreamCredit.writeAddresses (creditArgs b) at hv
      simp only [StreamCredit.writeAddresses,List.mem_cons,List.not_mem_nil,or_false] at hv
      change ¬(v.toNat ≤ (BitVec.ofNat 64 i).toNat ∧ (BitVec.ofNat 64 i).toNat < v.toNat+8)
      rw [addr]
      rcases hv with rfl|rfl|rfl|rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4)
    rwa [addr] at rest
  exact high _ (Nat.le_of_not_lt small)

theorem Installed.credit (bank : Installed p b m t slots) (g : Geometry p b) (c : StreamCredit.State) :
    Installed p b (creditBytes b m c) (creditBytes b t c) slots := by
  exact (((bank.writeState g (g.streamRead (d := 336) (by decide) (by decide)) rfl).writeState g
    (g.streamRead (d := 48) (by decide) (by decide)) rfl).writeState g
    (g.connRead (d := 2128) (by decide) (by decide)) rfl).writeState g
    (g.connRead (d := 72) (by decide) (by decide)) rfl

end Quic.StreamTell.Registered
