import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64WriterSites

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}

def dataSlots (a : Invocation) := (controlSlots a).tail

def stagedSlots (a : Invocation) (_tag : Address) :=
  dataSlots a

theorem stagedSafe (a : Invocation) (tag : Address) :
    SavedAcrossWriter .linuxRV (stagedSlots a tag) := by
  intro d w mem
  simp [stagedSlots,dataSlots,controlSlots,saved] at mem
  change d+8 ≤ 112+64 ∨ 112+80 ≤ d
  omega

structure Selected (l : Load .linuxRV) (a : Invocation) (m : Bytes) (q : Quic.StreamOut.State)
    (job : Transfer) (sel : Selector) (s : RAMMachine) : Prop where
  active : Active l a s 878 q.wire.length
  bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a)
  offset : HasWord s 10 (BitVec.ofNat 64 job.offset)
  fin : HasWord s 11 (finWord job.fin)
  count : HasWord s 12 (BitVec.ofNat 64 job.count)
  tag : HasWord s 22 sel.word

structure BeforeWriter (l : Load .linuxRV) (a : Invocation) (m : Bytes) (q : Quic.StreamOut.State)
    (job : Transfer) (sel : Selector) (tag : Address) (s : RAMMachine) : Prop where
  active : Active l a s (callOffset .data) q.wire.length
  bank : Installed .linuxRV a.b m (bytes a s) (requestWords .linuxRV a.b q job ++ stagedSlots a tag)
  arena : HasWord s 10 (a.b.arena)
  stream : HasWord s 11 (a.b.stream)
  request : HasWord s 12 (localPtr .linuxRV a.b 0)
  packet : HasWord s 13 (a.b.packet)
  output : HasWord s 14 (alignedOutput a.b q.wire.length)
  report : HasWord s 15 (localPtr .linuxRV a.b 64)
  tagValue : HasWord s 22 sel.word

end Quic.StreamOut.RISCV64
