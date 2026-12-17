import Proofs.QuicConnFreeRISCV64HeapPath
import Proofs.QuicConnFreeRISCV64Connect
import Proofs.QuicConnFreeRelease
import Expected.QuicConnFreeRISCV64Complete
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicConnFreeRISCV64Fetch

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}

theorem wrapper_bytes (e : Loaded load a) (f : CallFrame a s) :
    readsImage (mappedRead a.physical s) (buffers a).entry (fetchImage .linuxRV) := by
  intro i hi
  have scope := e.geometry.site .wrapper (d := i) hi
  have protectedAt := e.codeProtected _ (Part.member .wrapper _ _) _ scope
  have fixed := f.ram _ protectedAt
  change a.initial.mem[(a.physical ((buffers a).entry + BitVec.ofNat 64 i)).toNat]? =
    s.mem[(a.physical ((buffers a).entry + BitVec.ofNat 64 i)).toNat]? at fixed
  unfold mappedRead
  rw [← fixed,e.entry]
  exact e.wrapperCode i hi

theorem return_address (e : Loaded load a) (rx : Site) :
    (heapArgs (buffers a) rx).continuation =
      Quic.HeapFree.Registered.returnPC (a.calls.heap rx) := by
  have eq := e.link.releasePC e.incoming.1 rx
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [← entry] at eq
  rw [Quic.HeapFree.Registered.returnPC,eq]
  cases rx <;> simp only [heapArgs,BitVec.add_assoc] <;> rfl

end Quic.ConnFree.RISCV64
