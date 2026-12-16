import Proofs.QuicDetectLossTiming
import Proofs.QuicDetectLossX86NoAck
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

structure ClockState (a : Invocation os) (s : Cpu) (off : Nat) : Prop extends Control a s where
  pc : s.rip = addr (buffers a).entry off
  base : s.regs.r15 = (buffers a).state
  index : s.regs.rbp = (space a)
  connPtr : s.regs.rbx = (connection a)
  ptr : s.regs.r12 = spacePtr a
  view : View (buffers a) (arena a s) (clearView a)
  number : s.mem.readSize .q (slot (buffers a) 16) = largest a

theorem AckState.clock {i : Nat} (h : AckState a s i) : ClockState a s i :=
  ⟨h.toControl,h.pc,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩

structure Measured (a : Invocation os) (s : Cpu) : Prop extends ClockState a s 115 where
  recent : s.regs.rax = latestW a.input.x
  smooth : s.regs.rcx = smoothW a.input.x

structure Maximum (a : Invocation os) (s : Cpu) : Prop extends ClockState a s 123 where
  rtt : s.regs.rax = maxW a.input.x

structure WithCutoff (a : Invocation os) (s : Cpu) : Prop extends ClockState a s 178 where
  delay : s.regs.r13 = delayW a.input.x
  cutoff : s.regs.rax = cutoffW a.input.x

end Quic.DetectLoss.Machine.X86_64
