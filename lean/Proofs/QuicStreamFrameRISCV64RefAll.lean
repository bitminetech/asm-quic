import Proofs.QuicStreamFrameRISCV64RefHead
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64RefTail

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

def recordLog (b : Buffers) : List Event :=
  refHeadLog b ++ refTailLog b

theorem recordScope (e : Loaded l a) :
    Scoped .linuxRV a.b (recordLog a.b) :=
  (refHeadScope e).append (refTailScope e)

theorem stageRecord (e : Loaded l a) (w : HeaderReady l a fit s) :
    ∃ t, Path engine .linuxRV a.b (recordLog a.b) s t ∧ BeforeAdd l a fit t := by
  obtain ⟨u,head,ready⟩ := writeRefHead e w
  obtain ⟨v,tail,done⟩ := writeRefTail e ready
  exact ⟨v,head.append tail,done⟩

end Quic.StreamFrame.RISCV64
