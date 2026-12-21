import Reference.QuicPacketBuild
import Proofs.QuicFramesOut

namespace Quic.PacketBuild

set_option maxHeartbeats 3000000

variable {q : Request} {s : FramesOut.State}

structure Valid (q : Request) (s : FramesOut.State) : Prop where
  start : q.frames.start ≤ 1104
  id : q.frames.space ≤ 2
  cid : q.destination.length ≤ 20
  bit : q.keyPhase.toNat ≤ 1
  number : q.number.toNat < 2^62
  sent : s.sent.toNat ≤ q.frames.crypto.length
  ranges : ∀ first rest, q.frames.ranges = first :: rest →
    AckFrame.Valid (FramesOut.ackInput q.frames first rest)

@[simp] theorem shortSize (q : Request) : (shortHeader q).length = q.destination.length + 1 := by
  simp [shortHeader]

@[simp] theorem longSize (q : Request) : (longHeader q).length = 15 + q.destination.length := by
  simp [longHeader]
  omega

@[simp] theorem numberSize (q : Request) : (numberBytes q).length = 4 := by
  simp [numberBytes]

theorem tokenSize {n : Nat} (h : n ≤ 1161) :
    (Vput.encode (UInt64.ofNat n) (by simp; omega)).length =
      if n < 64 then 1 else 2 := by
  unfold Vput.encode
  rw [AckFrame.encoding_size]
  have : n % 2^64 = n := Nat.mod_eq_of_lt (by omega)
  simp [this, show n < 16384 by omega]

theorem Valid.headerFits (e : Valid q s) :
    q.frames.start + (header q).size ≤ 1184 ∧
    q.frames.start + (header q).leading.length + (header q).gap +
      (header q).trailing.length ≤ 1184 := by
  have := e.start
  have := e.cid
  unfold header
  split
  · simp only [Header.size, shortSize, numberSize, if_true]; omega
  split
  · split
    · next ok =>
      have lim : q.retry.length ≤ 1161 := by omega
      simp only [Header.size, List.length_append, longSize, numberSize, if_true, tokenSize lim]
      split <;> omega
    · simp only [Header.size, longSize, List.length_nil, Bool.false_eq_true, if_false]; omega
  · simp only [Header.size, longSize, numberSize, if_true]; omega

theorem Valid.child (e : Valid q s) :
    FramesOut.Valid (frameRequest q (header q)) (prepare q s (header q)) := by
  refine ⟨e.headerFits.1,rfl,by change 0 ≤ AddRef.capacity; exact Nat.zero_le _,e.sent,?_⟩
  intro first rest rs
  have v := e.ranges first rest rs
  exact ⟨e.headerFits.1,v.clock,v.id,v.arrival,v.first,v.count,v.order⟩

theorem Valid.accounting (e : Valid q s) :
    FramesOut.Within (frameRequest q (header q)) s.app.connSent s.sent.toNat
      (reference q s).frames := by
  by_cases h : (header q).ready = true
  · simp only [reference, if_pos h]
    exact FramesOut.accounting e.child
  · simp only [reference, if_neg h]
    exact e.child.initial

theorem Valid.capacity (e : Valid q s) :
    q.frames.start + (reference q s).head.size + (reference q s).frames.app.wire.length + 16 ≤ 1200 := by
  exact Nat.add_le_add_right e.accounting.room 16

theorem Valid.numberStep (e : Valid q s) :
    (reference q s).nextNumber.toNat =
      q.number.toNat + if (reference q s).frames.app.wire.isEmpty then 0 else 1 := by
  change (if (reference q s).frames.app.wire.isEmpty then q.number else q.number + 1).toNat = _
  by_cases h : (reference q s).frames.app.wire.isEmpty = true
  · simp only [if_pos h, Nat.add_zero]
  · have := e.number
    rw [if_neg h, if_neg h]
    simp [UInt64.toNat_add]
    omega

theorem blocked (q : Request) (s : FramesOut.State) (initial : q.frames.space = 0)
    (large : 1161 - q.frames.start - q.destination.length < q.retry.length) :
    (reference q s).nextNumber = q.number ∧ (reference q s).frames.app.wire = [] ∧
    (reference q s).head = ⟨longHeader q,0,[],false⟩ ∧
    (reference q s).frames.sent = s.sent ∧ (reference q s).frames.app.flags = s.app.flags := by
  simp [reference,header,initial,Nat.not_le_of_lt large,prepare,AppFrames.initial]

end Quic.PacketBuild
