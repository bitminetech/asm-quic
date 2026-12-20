import Proofs.QuicOnClientHelloRISCV64OctetReadField
import Proofs.QuicOnClientHelloRemaining

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read)

structure SessionLengthAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (xs : Wire) (off : Nat) : Prop where
  exit : ExitAt l a s off
  outside : ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
    bytes a s v.toNat = bytes a a.initial v.toNat
  tail : Span a.b (bytes a s) (a.b.start+2+32+1) xs
  conn : HasWord s 9 a.b.connection
  limit : HasWord s 20 a.b.stop
  work : HasWord s 26 a.b.work
  tls : HasWord s 18 a.b.tls
  base : HasWord s 25 a.b.stateBase
  key : HasWord s 22 0
  group : HasWord s 24 0
  flags : HasWord s 21 0
  next : HasWord s 10 (a.b.start+2+32+1)

def lengthLog (b : Buffers) (α : Type) :=
  advanceLog b (Sum (List Rd8.TraceEvent) α) False ++
    Octet.fieldLog .session b (b.start+2+32) α

theorem readSessionLength (e : Loaded l a) (z : DecoderImage a) (y : Octet.DecoderImage a)
    (rest : Children RAMMachine) {xs ys : Wire} {n : Nat}
    (field : OnEE.word (incomingWire a.b (bytes a a.initial)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (n,ys)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest))
      (lengthLog a.b rest.Log) a.initial t ∧ SessionLengthAt l a t ys 154 ∧
      HasWord t 11 (BitVec.ofNat 64 n) := by
  obtain ⟨hi,wire,read,_⟩ := byte_read sid
  have enough : ¬ xs.length < 32 := by
    intro small
    rw [List.drop_eq_nil_of_le (by omega)] at wire
    contradiction
  have nonempty : xs.drop 32 ≠ [] := by rw [wire];simp
  obtain ⟨s,init,h⟩ := advanceRandom e z (Octet.decodedChildren a rest) field
  rw [if_neg enough,if_neg nonempty] at h
  have live := h.tail
  rw [wire] at live
  obtain ⟨t,run,r⟩ := Octet.readField .session e y rest
    h.exit.pc h.exit.sp h.cursor live read
  have change := r.reply.changed
  have more : Span a.b (bytes a s) (a.b.start+2+32+1) ys :=
    Span.advance (xs := [hi]) live
  refine ⟨_,?_,⟨r.exit h.exit,?_,more.preserved e.geometry (fun v ok _ => change.outside v ok),
    ?_,?_,?_,?_,?_,?_,?_,?_,r.next⟩,r.result⟩
  · simp only [advanceLog,if_neg enough] at init
    unfold lengthLog advanceLog
    exact init.append run
  · intro v ok
    exact (change.outside v ok).trans (h.outside v ok)
  · exact r.kept (j := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.conn
  · exact r.kept (j := 20) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.limit
  · exact r.kept (j := 26) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.work
  · exact r.kept (j := 18) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.tls
  · exact r.kept (j := 25) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.base
  · exact r.kept (j := 22) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.key
  · exact r.kept (j := 24) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.group
  · exact r.kept (j := 21) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h.flags

end Quic.OnClientHello.RISCV64
