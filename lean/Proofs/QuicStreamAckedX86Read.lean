import Proofs.QuicStreamAckedX86Boot
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


def key (a : Invocation os) := BitVec.ofNat 64 (input a).stream

def streamPtr (a : Invocation os) := (buffers a).state + key a

theorem key_word (a : Invocation os) : key a =
    RangesAdd.readWord (bytes a.initial.mem) (buffers a).request.toNat := by
  unfold key input request requestAt
  simp

structure Fields (a : Invocation os) (s : Cpu) : Prop where
  pc : s.rip = addr (buffers a).entry 38
  running : s.ms = none
  sp : s.regs.rsp = frame (buffers a)
  ptr : s.regs.rbp = streamPtr a
  start : s.regs.r12 = (input a).start
  stop : s.regs.r13 = (input a).incoming.stop
  arg : s.regs.rsi = (buffers a).request
  fixed : Fixed a s
  saved : Saved (buffers a) a.initial (key a) s.mem
  writes : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

structure Reads (a : Invocation os) (m : Mem) : Prop where
  r0 : m.readSize .q ((buffers a).request) = key a
  r8 : m.readSize .q ((buffers a).request + 8) = (input a).start
  r16 : m.readSize .q ((buffers a).request + 16) = (input a).length
  r24 : m.readSize .q ((buffers a).request + 24) = (input a).fin

theorem request_words (e : Loaded l a) {m : Mem}
    (h : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem m) : Reads a m := by
  constructor
  · rw [key_word]
    simpa using input_read e.geometry h 0 (by decide)
  · exact input_read e.geometry h 8 (by decide)
  · exact input_read e.geometry h 16 (by decide)
  · exact input_read e.geometry h 24 (by decide)

theorem stack_image (e : Loaded l a) {m : Mem}
    (h : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem m) :
    readsImage m.read (buffers a).entry x86Image := by
  apply image_preserved e.geometry _ h
  simpa only [buffers,e.caller] using e.wrapperImage

end Quic.StreamAcked.X86_64
