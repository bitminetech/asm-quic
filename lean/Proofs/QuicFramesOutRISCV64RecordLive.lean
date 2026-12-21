import Proofs.QuicFramesOutRecordSlots
import Expected.QuicFramesOutRISCV64RecordCall
import Proofs.QuicFramesOutGateProtect
import Expected.QuicFramesOutRISCV64GateImage
import Proofs.QuicFramesOutRISCV64WriteCrypto

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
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

variable {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

variable {c : Address}
open Quic.StreamFree.Registered (wordAt)

def refSlots (a : Invocation) (c : Address) := (200,c)::(192,(1 : Address))::dataSlots a

structure BeforeRecord (l : Load .linuxRV) (a : Invocation) (m : Bytes) (n : Nat)
    (c : Address) (s : RAMMachine) : Prop where
  active : Active l a s (callOffset Call.cryptoRecord) n
  bank : Installed .linuxRV a.b m (bytes a s) (refSlots a c)
  packet : HasWord s 10 (a.b.packet)
  kind : HasWord s 11 (refKind .linuxRV a.b)

structure AtRecord (a : Invocation) (m : Bytes) (c : Address) (s : RAMMachine) : Prop where
  frame : CallFrame a s
  bank : Installed .linuxRV a.b m (bytes a s) (refSlots a c)
  pc : s.regs.get? .PC = some (a.b.child .record)
  sp : HasWord s 2 (childSP .linuxRV a.b)
  packet : HasWord s 10 (a.b.packet)
  kind : HasWord s 11 (refKind .linuxRV a.b)
  link : s.regs.get? .x1 = some (resume a.b Call.cryptoRecord)

theorem enterRecord (e : Loaded l a) (z : RecordImage a) (h : BeforeRecord l a m n c s) :
    let t := callStep l.actualEntry (callOffset Call.cryptoRecord) (a.b.child Call.cryptoRecord.kind) s
    Path engine .linuxRV a.b [callEvent a.b Call.cryptoRecord] s t ∧ AtRecord a m c t := by
  intro t
  obtain ⟨path,r⟩ := launch .cryptoRecord e h.active h.bank z.aligned
  exact ⟨path,r.frame,r.bank,r.pc,r.sp,h.packet.callKeep (by decide),h.kind.callKeep (by decide),r.link⟩

theorem AtRecord.inputs (h : AtRecord a m c s) :
    wordAt (bytes a s) (refKind .linuxRV a.b) = (1 : Address) ∧
    wordAt (bytes a s) (refValue .linuxRV a.b) = c := by
  have kind : (bodyStart .linuxRV + refKindOffset .linuxRV,(1 : Address)) ∈ refSlots a c := by
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have slot : (bodyStart .linuxRV + refValueOffset .linuxRV,c) ∈ refSlots a c := by
    exact List.mem_cons_self
  exact ⟨h.bank.value _ _ kind,h.bank.value _ _ slot⟩

theorem AtRecord.controls (h : AtRecord a m c s) :
    Installed .linuxRV a.b m (bytes a s) (dataSlots a) :=
  h.bank.drop.drop

end Quic.FramesOut.RISCV64
