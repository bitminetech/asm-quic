import Expected.QuicHandshakeCompleteX86DiscardCode
import Proofs.QuicHandshakeCompleteX86Start
import Proofs.QuicHandshakeCompleteDiscardLink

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

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

structure DiscardArgs (a : Invocation os) (s : Cpu) : Prop extends Launched a .discard s where
  state : s.regs.rdi = (buffers a).state
  request : s.regs.rsi = (buffers a).arg os.profile

def actual (a : Invocation os) (d : Children l) (s : Cpu) : DiscardSpace.Registered.Buffers :=
  ⟨(d.load .discard).actualEntry,s.regs.rdi,s.regs.rsi,s.regs.rsp,s.mem.readSize .q s.regs.rsp,a.extent⟩

abbrev ActualInput (a : Invocation os) (d : Children l) (s : Cpu) :=
  DiscardSpace.Registered.Input (bytes s.mem) (actual a d s)

def discardCall (a : Invocation os) (d : Children l) (s : Cpu) (i : ActualInput a d s) :
    DiscardSpace.Machine.X86_64.Invocation os := ⟨s,d.load .discard,a.extent,a.readable,a.writable,a.executable,i⟩

theorem DiscardArgs.layout (h : DiscardArgs a s) (e : Loaded l a) (d : Children l) :
    actual a d s = discardBuffers (buffers a) d := by
  unfold actual discardBuffers
  rw [continuation_eq (bound_calls e d)]
  rw [h.link,h.state,h.request,h.sp,child_sp]
  rfl

def DiscardArgs.input (h : DiscardArgs a s) (e : Loaded l a) (d : Children l)
    (i : DiscardSpace.Registered.Input (bytes s.mem) (discardBuffers (buffers a) d)) : ActualInput a d s := by
  unfold ActualInput
  rw [h.layout e d]
  exact i

theorem DiscardArgs.pc_eq (h : DiscardArgs a s) (e : Loaded l a) (d : Children l) :
    s.rip = (d.load .discard).actualEntry := by
  rw [destination (bound_calls e d)]
  exact h.pc

end Quic.HandshakeComplete.Machine.X86_64
