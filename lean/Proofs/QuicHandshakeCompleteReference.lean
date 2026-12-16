import Proofs.QuicDiscardSpaceHandoff

namespace Quic.HandshakeComplete.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree (allocatedBlock_spec blocks_apart)
open Quic.DropSpaceRecords (readWord readBound decode ring writeWord_outside WordContains)
open Quic.DiscardSpace (Same discarded)
open Quic.DiscardSpace.Registered (Loan Handoff Outcome reference_total
  handshake_decode info_bounds metadata_apart)
set_option maxHeartbeats 650000
variable {m arg : Bytes} {n c : Nat}

def serverLoan (a : Handshake m n c) (srv : server m c) : Loan m n ⟨c,1⟩ where
  toNode := a.toNode
  selection := by change 1 < 3; decide
  storage := a.storage srv
  recovery := a.recovery srv

theorem activate_outside (m : Bytes) (c i : Nat)
    (state : i < c + 8 ∨ c + 16 ≤ i)
    (flags : i < c + 72 ∨ c + 80 ≤ i)
    (tls : i < readWord m (c + 2032) ∨ readWord m (c + 2032) + 8 ≤ i) :
    activate m c i = m i := by
  unfold activate
  repeat' rw [writeWord_outside _ _ _ _ (by unfold WordContains; omega)]

theorem tls_after_table (a : Handshake m n c) :
    c + 2520 ≤ readWord m (c + 2032) := by
  obtain ⟨_,pick,_⟩ := a.tls
  have addr := (allocatedBlock_spec pick).2.2
  unfold HeapFree.payloadOffset at addr
  have := a.toNode.range.2
  omega

theorem tls_ring_disjoint (a : Handshake m n c) (srv : server m c)
    (live : discarded m ⟨c,1⟩ = false)
    (i : Nat) (hi : i < (ring m ⟨c,1⟩).count) :
    let r := ring m ⟨c,1⟩
    r.infoOffset i + 8 ≤ readWord m (c + 2032) ∨
      readWord m (c + 2032) + 8 ≤ r.infoOffset i := by
  let r := ring m ⟨c,1⟩
  obtain ⟨_,_,lo,up⟩ := info_bounds (serverLoan a srv) live i hi
  have count := (a.recovery srv live).count
  have pos : 0 < r.capacity := Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le hi count)
  obtain ⟨t,tp,tf⟩ := a.tls
  obtain ⟨b,bp,bf⟩ := (a.storage srv live).history pos
  obtain ⟨tm,_,ta⟩ := allocatedBlock_spec tp
  obtain ⟨bm,_,ba⟩ := allocatedBlock_spec bp
  have different := a.separate.2.2 pos
  have neq : t ≠ b := by
    intro eq
    subst t
    exact different (ta.trans ba.symm)
  have disjoint := blocks_apart a.heap tm bm neq
  unfold HeapFree.payloadOffset at ta ba
  unfold HeapAlloc.headerBytes at ta ba tf bf
  dsimp only [r] at *
  omega

theorem activate_handoff (a : Handshake m n c) (srv : server m c) :
    Handoff a.toNode (activate m c) := by
  have tls := tls_after_table a
  constructor
  · intro i hi
    have sep := a.toNode.apart hi
    have unused := metadata_apart a.heap a.tls hi
    exact activate_outside _ _ _ (by omega) (by omega) (by omega)
  · intro i hi
    exact activate_outside _ _ _ (by omega) (by omega) (by omega)
  · intro i lo hi
    exact activate_outside _ _ _ (by omega) (by omega) (by omega)
  · intro live i hi
    have first := (info_bounds (serverLoan a srv) live i hi).1
    have sep := tls_ring_disjoint a srv live i hi
    have room := a.toNode.range.2
    change a.heap.start ≤ _ at first
    apply StreamDropRx.readLE_agree
    intro j hj
    exact activate_outside _ _ _ (by omega) (by omega) (by omega)

private theorem server_discard (a : Handshake m n c) (srv : server m c)
    (u raw : Bytes) (h : Handoff a.toNode u) (req : decode raw = ⟨c,1⟩) :
    ∃ out, DiscardSpace.Result n u raw out := by
  let l : Loan m n ⟨c,1⟩ := serverLoan a srv
  have valid : Handoff l.toNode u := h
  have loan : Loan u n (decode raw) := by
    rw [req]
    exact Handoff.loan l valid
  obtain ⟨out,effect⟩ := reference_total loan
  exact ⟨out,effect.1⟩

private theorem same_self (n : Nat) (m : Bytes) : Same n m m := fun _ _ => rfl

theorem reference_total_handshake (a : Handshake m n (readWord arg 0)) :
    ∃ out, Result n m arg out := by
  let c := readWord arg 0
  by_cases srv : server m c
  · let raw := Confirm.handshake c
    have req : decode raw = ⟨c,1⟩ := handshake_decode (readBound arg 0)
    obtain ⟨out,effect⟩ := server_discard (c := c) a srv (activate m c) raw
      (activate_handoff (c := c) a srv) req
    refine ⟨out,?_⟩
    change server m (readWord arg 0) at srv
    simp only [Result,if_pos srv]
    exact ⟨activate m c,raw,same_self n _,same_self 16 _,effect⟩
  · refine ⟨activate m c,?_⟩
    change ¬ server m (readWord arg 0) at srv
    simp only [Result,if_neg srv]
    exact same_self n _

end Quic.HandshakeComplete.Registered
