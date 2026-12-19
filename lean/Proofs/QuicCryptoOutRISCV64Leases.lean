import Proofs.QuicCryptoOutRISCV64Key
import Proofs.QuicCryptoOutLeases
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem Transfer.suffix (e : Loaded load a) (k : Transfer a s) (sub : Load .linuxRV)
    (entry : sub.actualEntry = TlsAppend.atOffset a.calls.append.actualEntry (TlsAppend.prefixSize .linuxRV))
    (call : sub.actualCall = a.calls.append.actualCall) :
    Quic.TlsAppend.RISCV64.key sub (Quic.TlsAppend.RISCV64.afterPrefix a.calls.append (guest a s)) =
      TlsAppend.suffixKey .linuxRV (a.b.key .linuxRV a.x) := by
  have raw := k.bodyKey e sub call
  rw [entry,←e.located.append] at raw

  rw [raw]
  simp only [TlsAppend.suffixKey,Buffers.key,Buffers.appendKey,Nat.sub_zero]

theorem Transfer.resumeAddr (e : Loaded load a) :
    TlsAppend.continuation a.calls.append = a.b.resume .linuxRV .append := by
  have h : TlsAppend.continuation a.calls.append = a.b.resume .linuxRV .append :=
    Registered.resume e.link e.located e.incoming.1 .append
  exact h


end Quic.CryptoOut.RISCV64
