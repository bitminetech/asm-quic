import Proofs.QuicOnStreamFrameLimitPost
import Expected.QuicOnStreamFrameOwned
import Proofs.QuicOnResetStreamQueues

namespace Quic.OnStreamFrame.Registered

open Quic.HeapAlloc Quic.HeapFree
open Quic.OnStopSending (Same)
open Quic.PeerStream.Registered (referenceSplit found missingResult localResult peerResult peerRun
  initiatorBound ordinalBound ordinal param)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)

variable {b : Buffers} {m mem : Bytes} {p : Profile} {r : Resources b m}

open Quic.OnResetStream.Registered (DataWrite Retained dataRead)
open Quic.StreamDropRx (StreamSlot Chain)
open Quic.SegmentAdd (Ordered Record left lengthAt right)

def Queue {n : Nat} (h : Heap m n) (stream : Nat) (rx : List Nat) (a : Bytes) :=
  ∃ d : Heap a n, Same h d ∧ StreamSlot d stream ∧ Chain d stream rx ∧
    (∀ i ∈ rx, Record d i) ∧
    Ordered a (readLE a (stream+312) 8) rx

theorem Owned.resolve (o : Owned r) (nz : (resolved r).offset ≠ 0) :
    Queue o.heap (resolved r).offset o.rx (resolved r).arena := by
  unfold resolved at nz ⊢
  rw [referenceSplit] at nz ⊢
  split
  · rename_i h
    rw [if_pos h] at nz
    exact False.elim (nz rfl)
  rename_i h
  rw [if_neg h] at nz
  cases eq : found r.peer with
  | some slot =>
    obtain ⟨valid,receive,space,ordered⟩ := o.existing slot eq
    exact ⟨o.heap,Same.ident _,valid,receive,space,ordered⟩
  | none =>
    have rx := o.absent eq
    rw [eq] at nz
    simp only [missingResult,localResult,peerResult,peerRun] at nz ⊢
    rw [rx]
    split
    · rename_i h
      rw [if_pos h] at nz
      exact False.elim (nz rfl)
    rename_i h
    rw [if_neg h] at nz
    split
    · rename_i h
      rw [if_pos h] at nz
      exact False.elim (nz rfl)
    rename_i h
    rw [if_neg h] at nz
    split
    · rename_i h
      rw [if_pos h] at nz
      exact False.elim (nz rfl)
    rename_i h
    rw [if_neg h] at nz
    obtain ⟨heap,same,ready⟩ := OnStopSending.opened o.heap
      ⟨o.layout,r.peer.input.header,r.peer.input.distinct,r.peer.input.chain⟩
      (initiatorBound r.peer) (by have := ordinalBound r.peer; omega) (k := param r.peer 2160) (later := ordinal r.peer - param r.peer 2160)
    exact ⟨heap,same,(ready nz).slot,(ready nz).pending,by simp,trivial⟩

end Quic.OnStreamFrame.Registered
