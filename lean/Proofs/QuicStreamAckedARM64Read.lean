import Proofs.QuicStreamAckedARM64Boot
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


def key (a : Invocation os) := BitVec.ofNat 64 (input a).stream

def streamPtr (a : Invocation os) := (buffers a).state + key a

theorem key_word (a : Invocation os) : key a =
    RangesAdd.readWord (bytes a.initial.mem) (buffers a).request.toNat := by
  unfold key input request requestAt
  simp

structure Fields (a : Invocation os) (s : State) : Prop where
  pc : s.pc = (buffers a).entry + 44
  running : s.status = .Running
  sp : s.sp = frame (buffers a)
  state : reg s 19 = (buffers a).state
  ptr : reg s 20 = streamPtr a
  start : reg s 21 = (input a).start
  stop : reg s 22 = (input a).incoming.stop
  fin : reg s 3 = (input a).fin
  fixed : Fixed a s
  saved : Saved (buffers a) a.initial (key a) s.mem
  writes : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

structure Reads (a : Invocation os) (m : Memory) : Prop where
  r0 : m.read64 ((buffers a).request) = key a
  r8 : m.read64 ((buffers a).request + 8) = (input a).start
  r16 : m.read64 ((buffers a).request + 16) = (input a).length
  r24 : m.read64 ((buffers a).request + 24) = (input a).fin

theorem request_words (e : Loaded l a) {m : Memory}
    (h : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem m) : Reads a m := by
  constructor
  · rw [key_word]
    simpa using input_read e.geometry h 0 (by decide)
  · exact input_read e.geometry h 8 (by decide)
  · exact input_read e.geometry h 16 (by decide)
  · exact input_read e.geometry h 24 (by decide)

theorem stack_image (e : Loaded l a) {m : Memory}
    (h : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem m) :
    HasImage (buffers a).entry m := by
  apply image_preserved e.geometry _ h
  simpa only [buffers,e.caller] using e.wrapperImage

end Quic.StreamAcked.ARM64
