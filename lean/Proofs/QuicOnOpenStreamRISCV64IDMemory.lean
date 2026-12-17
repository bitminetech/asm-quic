import Proofs.QuicOnOpenStreamRISCV64EnterIDs
import Proofs.QuicOnOpenStreamIDMemory

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes} {i : Nat}

def idsGuest (a : Invocation) (s : RAMMachine) (i : Nat) : Quic.AssignIDs.RISCV64.Guest :=
  ⟨s,locator a.x a.b.state (a.b.locator .linuxRV),a.x.pending i,[],a.b.childSP .linuxRV,mapping a s,a.physical,a.footprint⟩

theorem ids_layout (e : Loaded load a) (k : AssignReady a m s) (h : Installed a.b a.x m i) :
    AssignIDs.LayoutAgreement (idsGuest a s i).layout (idsGuest a s i).input
      (Quic.AssignIDs.RISCV64.word (idsGuest a s i)) := by
  have data := h.actual e.geometry e.input.extent e.input.capacity k.held.view
  apply data.layout e.geometry e.input.extent k.staged
  exact fun v fit => mappedWord (a := a) (s := s) fit rfl

theorem ids_key (e : Loaded load a) (k : AssignReady a m s) (i : Nat) :
    Quic.AssignIDs.RISCV64.key a.calls.assign (idsGuest a s i) = assignKey .linuxRV a.b a.x i := by
  have key := assign_key e.link e.located e.incoming.1 a.x i
  exact key

end Quic.OnOpenStream.RISCV64
