import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64WritePair

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q}

def headerLog (b : Buffers) (fit : representable b.q) :=
  fieldsLog b fit ++ pairLog b fit

theorem headerCost (b : Buffers) (fit : representable b.q) :
    (headerLog b fit).length ≤ 110 := by
  have pair : (pairLog b fit).length = 4 := rfl
  have := fieldsCost b fit
  rw [headerLog,List.length_append,pair]
  omega

theorem headerScope (e : Loaded l a) (reach : reachesReader a.b.q fit) :
    Scoped .linuxRV a.b (headerLog a.b fit) :=
  (fieldsScope e reach).append (pairScope e reach)

theorem writeHeader (e : Loaded l a) (res : CheckedReader l a fit s 0) (reach : reachesReader a.b.q fit) :
    ∃ t, Path engine .linuxRV a.b (headerLog a.b fit) s t ∧ HeaderReady l a fit t := by
  obtain ⟨u,first,both⟩ := writeFields e res reach
  obtain ⟨t,last,ready⟩ := writePair e both
  exact ⟨t,first.append last,ready⟩

end Quic.StreamFrame.RISCV64
