import Proofs.QuicOnAckGoneLink
import Expected.QuicOnAckRISCV64GoneEnv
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

structure AtGone (a : Invocation) (m : Bytes) (slots : List (Nat × Address)) (v : Address) (s : RAMMachine) : Prop
    extends Launched a m (goneSlots .linuxRV a.b v slots) .retire s where
  stateArg : HasWord s 10 a.b.arena
  arg : HasWord s 11 (recordIn .linuxRV a.b)

theorem enterGone (e : Loaded l a) (z : GoneImage a) (h : Active l a q s (callOffset .retire))
    (bank : Installed .linuxRV a.b m (bytes a s) (goneSlots .linuxRV a.b v slots))
    (stateArg : HasWord s 10 a.b.arena)
    (arg : HasWord s 11 (recordIn .linuxRV a.b)) :
    let t := callStep l.actualEntry (callOffset .retire) (a.b.child Call.retire.kind) s
    Path engine .linuxRV a.b [callEvent a.b .retire] s t ∧ AtGone a m slots v t := by
  intro t
  have can : (a.b.child Call.retire.kind).toNat % 4 = 0 := by
    exact z.aligned
  have start := launch .retire e h bank can
  exact ⟨start.1,start.2,stateArg.callKeep (by decide),arg.callKeep (by decide)⟩

theorem AtGone.make (h : AtGone a m slots v s) (e : Loaded l a)
    (data : ∃ input : RecordGone.Registered.Input (bytes a s) (goneBuffers .linuxRV a.b),
      RecordGone.Registered.Resident input) :
    ∃ b : RecordGone.RISCV64.Invocation, GoneContext a s b ∧ RecordGone.Registered.Resident b.input := by
  let raw : RecordGone.Registered.Buffers :=
    ⟨(a.calls (Call.retire.index .linuxRV)).actualEntry,reg s .x10,reg s .x11,reg s .x2,reg s .x1,a.b.extent⟩
  have eq : raw = goneBuffers .linuxRV a.b := by
    unfold raw goneBuffers
    rw [← Call.retire.target e.located]
    have stateArg : reg s .x10 = a.b.arena := by
      have val : s.regs.get? .x10 = some a.b.arena := h.stateArg
      unfold reg;rw [val];rfl
    have arg : reg s .x11 = (recordIn .linuxRV a.b) := by
      have val : s.regs.get? .x11 = some (recordIn .linuxRV a.b) := h.arg
      unfold reg;rw [val];rfl
    have sp : reg s .x2 = (childSP .linuxRV a.b) := by
      have val : s.regs.get? .x2 = some (childSP .linuxRV a.b) := h.sp
      unfold reg;rw [val];rfl
    have link : reg s .x1 = (resume a.b .retire) := by
      have val : s.regs.get? .x1 = some (resume a.b .retire) := h.link
      unfold reg;rw [val];rfl
    rw [stateArg,arg,sp,link]
    rfl
  rw [← eq] at data
  obtain ⟨input,resident⟩ := data
  exact ⟨⟨s,(a.calls (Call.retire.index .linuxRV)),a.b.extent,a.physical,a.footprint,input⟩,
    ⟨rfl,rfl,eq,rfl,rfl⟩,resident⟩

end Quic.OnAck.RISCV64
