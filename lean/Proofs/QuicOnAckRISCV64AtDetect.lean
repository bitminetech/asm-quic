import Proofs.QuicOnAckDetectLink
import Expected.QuicOnAckRISCV64DetectEnv
import Proofs.QuicOnAckRISCV64Launch

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address} {q : Request}

structure AtDetect (a : Invocation) (m : Bytes) (slots : List (Nat × Address)) (v : Address) (s : RAMMachine) : Prop
    extends Launched a m (detectSlots .linuxRV a.b v slots) .detect s where
  stateArg : HasWord s 10 a.b.arena
  arg : HasWord s 11 (detectArg .linuxRV a.b)

theorem enterDetect (e : Loaded l a) (z : DetectImage a) (h : Active l a q s (callOffset .detect))
    (bank : Installed .linuxRV a.b m (bytes a s) (detectSlots .linuxRV a.b v slots))
    (stateArg : HasWord s 10 a.b.arena)
    (arg : HasWord s 11 (detectArg .linuxRV a.b)) :
    let t := callStep l.actualEntry (callOffset .detect) (a.b.child Call.detect.kind) s
    Path engine .linuxRV a.b [callEvent a.b .detect] s t ∧ AtDetect a m slots v t := by
  intro t
  have can : (a.b.child Call.detect.kind).toNat % 4 = 0 := by
    exact z.aligned
  have start := launch .detect e h bank can
  exact ⟨start.1,start.2,stateArg.callKeep (by decide),arg.callKeep (by decide)⟩

theorem AtDetect.make (h : AtDetect a m slots v s) (e : Loaded l a)
    {x : DetectLoss.Expected.Input} {r : DetectLoss.Registered.Ring}
    (data : ∃ input : DetectLoss.Registered.Input (bytes a s) (detectBuffers .linuxRV a.b),
      DetectLoss.Registered.Storage input ∧ input.c = a.b.conn ∧ input.x = x ∧ input.ring = r) :
    ∃ b : DetectLoss.Machine.RISCV64.Invocation, DetectContext a s b ∧ DetectLoss.Registered.Storage b.input ∧ b.input.c = a.b.conn ∧ b.input.x = x ∧ b.input.ring = r := by
  let raw : DetectLoss.Registered.Buffers :=
    ⟨(a.calls (Call.detect.index .linuxRV)).actualEntry,reg s .x10,reg s .x11,reg s .x2,reg s .x1,a.b.extent⟩
  have eq : raw = detectBuffers .linuxRV a.b := by
    unfold raw detectBuffers
    rw [← Call.detect.target e.located]
    have stateArg : reg s .x10 = a.b.arena := by
      have val : s.regs.get? .x10 = some a.b.arena := h.stateArg
      unfold reg;rw [val];rfl
    have arg : reg s .x11 = (detectArg .linuxRV a.b) := by
      have val : s.regs.get? .x11 = some (detectArg .linuxRV a.b) := h.arg
      unfold reg;rw [val];rfl
    have sp : reg s .x2 = (childSP .linuxRV a.b) := by
      have val : s.regs.get? .x2 = some (childSP .linuxRV a.b) := h.sp
      unfold reg;rw [val];rfl
    have link : reg s .x1 = (resume a.b .detect) := by
      have val : s.regs.get? .x1 = some (resume a.b .detect) := h.link
      unfold reg;rw [val];rfl
    rw [stateArg,arg,sp,link]
    rfl
  rw [← eq] at data
  obtain ⟨input,resident⟩ := data
  exact ⟨⟨s,(a.calls (Call.detect.index .linuxRV)),a.b.extent,a.physical,a.footprint,input⟩,
    ⟨rfl,rfl,eq,rfl,rfl⟩,resident⟩

end Quic.OnAck.RISCV64
