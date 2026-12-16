import Proofs.QuicStreamAckedBelow
import Proofs.QuicStreamAckedRISCV64MotionUse
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {b : Bool} {eng : Engines d (buffers a)}

theorem Saved.borrow {m u : Bytes} {v : Address} (h : Saved p s v m)
    (g : Geometry .linuxRV p) (w : MemoryFrame (borrowed .linuxRV p) m u) :
    Saved p s v u := by
  apply h.transport
  intro i fit
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro j hj
  have endFit := (stackFit g fit.1).2.2
  have nat : (slot p i + BitVec.ofNat 64 j).toNat = (slot p i).toNat + j := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [← nat]
  exact w _ (g.keep_local (i := i) fit.1 hj)

end Quic.StreamAcked.RISCV64
