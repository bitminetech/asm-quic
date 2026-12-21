import Proofs.QuicOnAckNested
import Proofs.QuicOnAckRISCV64Invoke
import Proofs.QuicOnAckRISCV64Setup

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

variable {origin : RAMMachine}
variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)}

structure Launched (a : Invocation) (m : Bytes) (slots : List (Nat × Address))
    (j : Call) (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop where
  frame : CallFrame (origin := origin) a s
  bank : Installed .linuxRV a.b m (bytes a s) slots
  pc : s.regs.get? .PC = some (a.b.child j.kind)
  sp : HasWord s 2 (childSP .linuxRV a.b)
  link : s.regs.get? .x1 = some (resume a.b j)

theorem launch {q : Request} (j : Call) (e : Loaded l a) (act : Active (origin := origin) l a q s (callOffset j))
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (dest : (a.b.child j.kind).toNat % 4 = 0) :
    let t := callStep l.actualEntry (callOffset j) (a.b.child j.kind) s
    Path engine .linuxRV a.b [callEvent a.b j] s t ∧ Launched (origin := origin) a m slots j t := by
  intro t
  obtain ⟨path,pc,f,ret⟩ := invokePath j e act.atSite dest
  have sp : HasWord s 2 (childSP .linuxRV a.b) := by
    simpa [childSP,Profile.stack] using act.sp
  exact ⟨path,f,bank,pc,sp.callKeep (by decide),ret⟩

end Quic.OnAck.RISCV64
