import Proofs.QuicOnStopSendingFresh

namespace Quic.OnStopSending.Registered

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDrop (Field heapAfterField flagsField viewHeap viewSlot viewChain view_read)
open Quic.StreamResetLocal (Queues)
open Quic.PeerStream.Registered (referenceSplit found missingResult localResult peerResult peerRun
  initiatorBound ordinalBound ordinal param)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)

variable {b : Buffers} {m mem : Bytes} {p : Profile} {r : Resources b m}

theorem Owned.resolve (o : Owned r) : Opened o.heap (resolved r) o.tx o.rx := by
  unfold resolved
  rw [referenceSplit]
  split
  · exact ⟨o.heap,Same.ident _,fun nz => False.elim (nz rfl)⟩
  cases eq : found r.peer with
  | some slot =>
    obtain ⟨valid,send,receive⟩ := o.existing slot eq
    exact ⟨o.heap,Same.ident _,fun _ => ⟨valid,send,receive⟩⟩
  | none =>
    obtain ⟨tx,rx⟩ := o.absent eq
    simp only [missingResult,localResult,peerResult,peerRun,tx,rx]
    split
    · exact ⟨o.heap,Same.ident _,fun nz => False.elim (nz rfl)⟩
    split
    · exact ⟨o.heap,Same.ident _,fun nz => False.elim (nz rfl)⟩
    split
    · exact ⟨o.heap,Same.ident _,fun nz => False.elim (nz rfl)⟩
    · exact opened o.heap ⟨o.layout,r.peer.input.header,r.peer.input.distinct,r.peer.input.chain⟩
        (initiatorBound r.peer) (by have := ordinalBound r.peer; omega)

theorem Owned.bypass (o : Owned r) (skip : ¬process (resolved r))
    (agree : PeerStream.Registered.Agree b.extent mem (resolved r).arena) :
    Outcome r o mem := by
  obtain ⟨h,same,_⟩ := o.resolve
  have stop : (resolved r).offset = 0 ∨
      StreamResetLocal.already (resolved r).arena (resolved r).offset = true := by
    unfold process at skip
    by_cases z : (resolved r).offset = 0
    · exact Or.inl z
    · exact Or.inr (by simpa using (show ¬StreamResetLocal.already (resolved r).arena
        (resolved r).offset = false from fun f => skip ⟨z,f⟩))
  refine ⟨⟨_,?_,agree⟩,⟨viewHeap h agree,same.start,same.top,?_⟩⟩
  · rcases stop with z|z <;> simp [Result,z]
  · intro off
    change (∃ block, allocatedBlock h off = some block) ↔ _
    rw [same.allocation]
    rcases stop with z|z <;> simp [retired,z]

theorem changeQueues (o : Owned r) (nz : (resolved r).offset ≠ 0) :
    ∃ h : Heap (update (resolved r) r.errorCode) b.extent,
      Same o.heap h ∧ Queues h (resolved r).offset o.tx o.rx := by
  obtain ⟨d,same,ready⟩ := o.resolve
  let off := (resolved r).offset
  have q := ready nz
  have first : StreamDrop.Field off (peerCode off r.errorCode.val) := by
    simp [StreamDrop.Field,peerCode,StreamDropRx.streamBytes]
  have q₁ := q.store first (Or.inl (by simp [off,peerCode,StreamDrop.headField]))
    (Or.inl (by simp [off,peerCode,StreamDropRx.headField]))
  have q₂ := q₁.code r.errorCode.val
  let w := Write.mk (flagsField off) 8 (notify r).toNat
  have last : StreamDrop.Field off w := by simp [StreamDrop.Field,w,flagsField,StreamDropRx.streamBytes]
  have q₃ := q₂.store last (Or.inl (by simp [off,w,flagsField,StreamDrop.headField]))
    (Or.inl (by simp [off,w,flagsField,StreamDropRx.headField]))
  exact ⟨heapAfterField _ q₂.slot last,⟨same.start,same.top,same.blocks,same.freeList⟩,q₃⟩

theorem outputValue (g : Geometry p b) (nz : (resolved r).offset ≠ 0)
    (word : wordAt mem (b.output+8) = BitVec.ofNat 64 (resolved r).offset) :
    StreamDrop.Registered.offsetWord mem (b.drop p) = (resolved r).offset := by
  have bounds := selected_bounds r nz
  have valid : b.state.toNat + b.extent ≤ 2^64 := g.state
  have h := congrArg BitVec.toNat word
  unfold wordAt at h
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (resolved r).offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show readLE mem (b.output+8).toNat 8 < 2^64 from StreamDrop.readLE_bound _ _ _)] at h
  exact h

end Quic.OnStopSending.Registered
