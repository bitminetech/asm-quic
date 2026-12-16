import Proofs.QuicHandshakeCompleteX86Call
import Proofs.QuicHandshakeCompleteView
import Proofs.QuicHandshakeCompleteX86First
import Proofs.QuicHandshakeCompleteGeometry

namespace Quic.HandshakeComplete.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.HeapFree.X86_64 (ambient)

def Fixed (a : Invocation os) (s : Cpu) : Prop :=
  ambient s = ambient a.initial ∧
  s.regs.r12 = a.initial.regs.r12 ∧
  s.regs.r13 = a.initial.regs.r13 ∧
  s.regs.r14 = a.initial.regs.r14 ∧
  s.regs.r15 = a.initial.regs.r15

structure Control (a : Invocation os) (s : Cpu) : Prop where
  running : s.ms = none
  sp : s.regs.rsp = frame (buffers a)
  fixed : Fixed a s
  saved : Spills (buffers a) a.initial s.mem
  writes : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem s.mem

theorem Control.image (h : Control a s) (e : Loaded l a) :
    readsImage s.mem.read (buffers a).entry x86Image := by
  apply h.writes.image
  · simpa only [buffers,e.caller] using e.wrapperImage
  intro i lt
  apply e.geometry.protect_code
  apply address_inside _ e.geometry.codeValid
  change i < ((buffers a).code os.profile).size
  rw [code_size]
  exact lt

end Quic.HandshakeComplete.Machine.X86_64
