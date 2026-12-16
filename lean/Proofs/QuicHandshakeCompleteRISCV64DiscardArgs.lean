import Expected.QuicHandshakeCompleteRISCV64DiscardCode
import Proofs.QuicHandshakeCompleteRISCV64Start
import Proofs.QuicHandshakeCompleteDiscardLink

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

structure DiscardArgs (a : Invocation) (s : RAMMachine) : Prop extends Launched a .discard s where
  state : s.regs.get? .x10 = some (buffers a).state
  request : s.regs.get? .x11 = some ((buffers a).arg .linuxRV)

def actual (a : Invocation) (d : Children l) (s : RAMMachine) : DiscardSpace.Registered.Buffers :=
  ⟨(d.load .discard).actualEntry,reg s .x10,reg s .x11,reg s .x2,reg s .x1,a.extent⟩

abbrev ActualInput (a : Invocation) (d : Children l) (s : RAMMachine) :=
  DiscardSpace.Registered.Input (mappedBytesView a.physical s) (actual a d s)

def discardCall (a : Invocation) (d : Children l) (s : RAMMachine) (i : ActualInput a d s) :
    DiscardSpace.Machine.RISCV64.Invocation := ⟨s,d.load .discard,a.extent,a.physical,a.footprint,i⟩

theorem DiscardArgs.layout (h : DiscardArgs a s) (e : Loaded l a) (d : Children l) :
    actual a d s = discardBuffers (buffers a) d := by
  unfold actual discardBuffers
  rw [continuation_eq (bound_calls e d)]
  have ra : s.regs.get? .x1 = some (linkPC (buffers a) .discard) := h.link
  have sp : s.regs.get? .x2 = some (frame (buffers a)) := h.sp
  simp only [reg,h.state,h.request,ra,sp,Option.getD_some]
  simp [Buffers.childSP,Quic.Put24.Contract.Profile.stack,Buffers.frameBase,ownSize,frame,buffers]

def DiscardArgs.input (h : DiscardArgs a s) (e : Loaded l a) (d : Children l)
    (i : DiscardSpace.Registered.Input (mappedBytesView a.physical s) (discardBuffers (buffers a) d)) : ActualInput a d s := by
  unfold ActualInput
  rw [h.layout e d]
  exact i

theorem DiscardArgs.pc_eq (h : DiscardArgs a s) (e : Loaded l a) (d : Children l) :
    s.regs.get? .PC = some (d.load .discard).actualEntry := by
  rw [destination (bound_calls e d)]
  exact h.pc

end Quic.HandshakeComplete.Machine.RISCV64
