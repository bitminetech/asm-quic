import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64Admission

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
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

variable {flags : UInt64} {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

open Quic.StreamFree.Registered (wordAt)

theorem Active.storeNext {i j n : Nat} {s : RAMMachine} {base p : Address}
    {off width : Nat} {data : BitVec (8*width)}
    (h : Active l a s i n)
    (next : At (a := a) l (storeStep base off s p width data) j) :
    Active l a (storeStep base off s p width data) j n :=
  ⟨next,h.sp.storeKeep,
    h.arena.storeKeep,
    h.packet.storeKeep,
    h.connection.storeKeep,
    h.cursor.storeKeep,
    h.limit.storeKeep,
    h.report.storeKeep,
    h.space.storeKeep,
    h.start.storeKeep⟩

end Quic.AppFrames.RISCV64
