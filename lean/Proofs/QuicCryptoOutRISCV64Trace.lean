import Proofs.QuicCryptoOutRISCV64TLS
import Proofs.QuicCryptoOutRISCV64Calls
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

variable {es fs : List TlsAppend.Access}

theorem appendUnique {u : RAMMachine} (x : transition a .append s u)
    (y : transition a .append s t) : u = t := by
  obtain ⟨_,r,run,rfl⟩ := x
  obtain ⟨_,q,other,rfl⟩ := y
  exact (Quic.TlsAppend.RISCV64.deterministic run.1 other.1).2

theorem Transfer.appendPath (k : Transfer a s) (w : appendWitness a s t es) :
    Route engine .linuxRV a.b (children a) [.transcript es] s t := by
  have run : transition a .append s t := ⟨es,w.2⟩
  exact .call .append k.pc run ⟨coverage_checked,w⟩ (fun _ => appendUnique run)

theorem Transfer.invoke (e : Loaded load a) (k : Transfer a s) (known : Quic.HeapAlloc.RISCV64.KeepsRegs a.initial s) :
    ∃ es t, appendWitness a s t es := by
  have h := k.loaded e known
  obtain ⟨es,t,run⟩ := (coverage_checked).2.terminationAndBounds.1 a.calls.append (guest a s) h
  exact ⟨es,t.machine,h,t,run,rfl⟩

theorem Transfer.traceBound (e : Loaded load a) (k : Transfer a s) (w : appendWitness a s t es) :
    es.length ≤ 16 + 6 * a.x.request.count := by
  obtain ⟨h,u,run,_⟩ := w
  have le := (coverage_checked).2.terminationAndBounds.2 a.calls.append (guest a s) es u h run
  change es.length ≤ (TlsAppend.prefixSites .linuxRV).length +
    TlsAppend.workBound .linuxRV (Quic.TlsAppend.RISCV64.alignedKey a.calls.append (guest a s)).count at le
  rw [k.key e] at le
  change es.length ≤ 2 + (14 + 6 * a.x.request.count) at le <;> omega

theorem Transfer.sameTrace {b : Invocation} {other : Load .linuxRV} {u v : RAMMachine}
    (e : Loaded load a) (e' : Loaded other b) (k : Transfer a s) (k' : Transfer b u)
    (w : appendWitness a s t es) (w' : appendWitness b u v fs)
    (same : a.b = b.b) (pub : Public a.x b.x) : es = fs := by
  obtain ⟨h,z,run,_⟩ := w
  obtain ⟨h',z',run',_⟩ := w'
  apply (coverage_checked).2.publicControlAndAddresses a.calls.append b.calls.append
    (guest a s) (guest b u) es fs z z' h h' run run'
  exact (k.key e).trans (by rw [same,pub.request,pub.used];exact (k'.key e').symm)

end Quic.CryptoOut.RISCV64
