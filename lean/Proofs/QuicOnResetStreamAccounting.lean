import Proofs.QuicOnResetStreamReceived

namespace Quic.OnResetStream.Registered

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDrop (Field heapAfterField flagsField viewHeap viewSlot viewChain view_read)
open Quic.OnStopSending (Same)
open Quic.PeerStream.Registered (referenceSplit found missingResult localResult peerResult peerRun
  initiatorBound ordinalBound ordinal param)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)

variable {b : Buffers} {m mem : Bytes} {p : Profile} {r : Resources b m}

theorem Owned.resolve (o : Owned r) : Received (conn r) o.heap (resolved r) o.rx := by
  unfold resolved
  rw [referenceSplit]
  split
  · exact ⟨o.heap,Same.ident _,fun nz => False.elim (nz rfl)⟩
  cases eq : found r.peer with
  | some slot =>
    obtain ⟨valid,receive,delivered⟩ := o.existing slot eq
    exact ⟨o.heap,Same.ident _,fun _ => ⟨valid,receive,delivered⟩⟩
  | none =>
    have rx := o.absent eq
    simp only [missingResult,localResult,peerResult,peerRun,rx]
    split
    · exact ⟨o.heap,Same.ident _,fun nz => False.elim (nz rfl)⟩
    split
    · exact ⟨o.heap,Same.ident _,fun nz => False.elim (nz rfl)⟩
    split
    · exact ⟨o.heap,Same.ident _,fun nz => False.elim (nz rfl)⟩
    · exact received o.heap ⟨o.layout,r.peer.input.header,r.peer.input.distinct,r.peer.input.chain⟩
        (initiatorBound r.peer) (by have := ordinalBound r.peer; omega) o.total

theorem Owned.bypass (o : Owned r) (skip : ¬accepted (resolved r) (conn r) r.size)
    (agree : PeerStream.Registered.Agree b.extent mem (resolved r).arena) :
    Outcome r o mem := by
  obtain ⟨h,same,_⟩ := o.resolve
  refine ⟨⟨_,?_,agree⟩,⟨viewHeap h agree,same.start,same.top,?_⟩⟩
  · unfold conn at skip
    simp only [Result,if_neg skip]
  · intro off
    change (∃ block, allocatedBlock h off = some block) ↔ _
    rw [same.allocation]
    unfold conn at skip
    simp [retired,skip]

end Quic.OnResetStream.Registered
