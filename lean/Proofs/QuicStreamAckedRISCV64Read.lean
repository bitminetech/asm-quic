import Proofs.QuicStreamAckedRISCV64Boot
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def key (a : Invocation) := BitVec.ofNat 64 (input a).stream

def streamPtr (a : Invocation) := (buffers a).state + key a

theorem key_word (a : Invocation) : key a =
    RangesAdd.readWord (bytes a a.initial) (buffers a).request.toNat := by
  unfold key input request requestAt
  simp

structure Fields (a : Invocation) (s : RAMMachine) : Prop where
  pc : s.regs.get? .PC = some (address (buffers a).entry 44)
  sp : HasWord s 2 (frame (buffers a))
  state : HasWord s 9 (buffers a).state
  ptr : HasWord s 8 (streamPtr a)
  start : HasWord s 19 (input a).start
  stop : HasWord s 20 (input a).incoming.stop
  fin : HasWord s 13 (input a).fin
  scratch : Scratch s
  fixed : Fixed a s
  saved : Saved (buffers a) a.initial (key a) (bytes a s)
  writes : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)

structure Reads (a : Invocation) (m : Bytes) : Prop where
  r0 : wordAt m ((buffers a).request) = key a
  r8 : wordAt m ((buffers a).request + 8) = (input a).start
  r16 : wordAt m ((buffers a).request + 16) = (input a).length
  r24 : wordAt m ((buffers a).request + 24) = (input a).fin

theorem request_words (e : Loaded l a) {m : Bytes}
    (h : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) m) : Reads a m := by
  constructor
  · rw [key_word]
    simpa using input_read e.geometry h 0 (by decide)
  · exact input_read e.geometry h 8 (by decide)
  · exact input_read e.geometry h 16 (by decide)
  · exact input_read e.geometry h 24 (by decide)

theorem request_scope (e : Loaded l a) (d : Nat) (fit : d+8 ≤ 32) (align : d%8 = 0) :
    let p := buffers a
    canRead p (p.request + BitVec.ofNat 64 d) 8 ∧
    (p.request + BitVec.ofNat 64 d).toNat+8 ≤ 2^64 := by
  let p := buffers a
  have nat : (p.request + BitVec.ofNat 64 d).toNat = p.request.toNat+d :=
    offset_nat e.geometry.inputValid fit (by decide : 0 < 8)
  have al : p.request.toNat % 8 = 0 := e.geometry.aligned.2
  have valid : p.request.toNat+32 ≤ 2^64 := e.geometry.inputValid
  exact ⟨⟨Or.inr (Or.inr rfl),by rw [nat]; omega,
    Or.inr (Or.inl (inside_offset e.geometry.inputValid fit (by decide)))⟩,by rw [nat]; omega⟩

end Quic.StreamAcked.RISCV64
