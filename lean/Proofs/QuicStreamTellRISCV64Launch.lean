import Proofs.QuicStreamTellNested
import Proofs.QuicStreamTellRISCV64Invoke
import Proofs.QuicStreamTellRISCV64Prepare

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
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

variable {slots : List (Nat × Address)}

structure Active (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (i : Nat) : Prop where
  atSite : At (a := a) l t i
  sp : HasWord t 2 (a.b.fp .linuxRV)
  arena : HasWord t 25 (a.b.arena)
  actions : HasWord t 26 a.b.actions
  stream : HasWord t 18 a.b.stream
  connection : HasWord t 9 a.b.connection
  freed : HasWord t 24 a.b.freed

structure Launched (a : Invocation) (m : Bytes) (slots : List (Nat × Address))
    (j : Call) (s : RAMMachine) : Prop where
  frame : CallFrame a s
  bank : Installed .linuxRV a.b m (bytes a s) slots
  pc : s.regs.get? .PC = some (a.b.child j.kind)
  sp : HasWord s 2 (childSP .linuxRV a.b)
  link : s.regs.get? .x1 = some (resume a.b j)

theorem launch (j : Call) (e : Loaded l a) (act : Active l a s (callOffset j))
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (dest : (a.b.child j.kind).toNat % 4 = 0) :
    let t := callStep l.actualEntry (callOffset j) (a.b.child j.kind) s
    Path engine .linuxRV a.b [callEvent a.b j] s t ∧ Launched a m slots j t := by
  intro t
  obtain ⟨path,pc,f,ret⟩ := invokePath j e act.atSite dest
  have sp : HasWord s 2 (childSP .linuxRV a.b) := by
    simpa [childSP,Profile.stack] using act.sp
  exact ⟨path,f,bank,pc,sp.callKeep (by decide),ret⟩

end Quic.StreamTell.RISCV64
