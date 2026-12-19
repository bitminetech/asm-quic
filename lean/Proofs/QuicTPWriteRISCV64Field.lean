import Proofs.QuicTPWriteRISCV64Emit

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

/-- The trace fixes the actual nested execution and the public reload and copy addresses. -/
def FieldTrace (a : Invocation) (k : Fin 6) (key v : EthLib.Networking.Quic.Varint)
    (off : Nat) (es : List (Observation CallLog)) : Prop :=
  ∃ log, Reports a k key v log ∧
    es = emittedTrace a.b k off (TPInt.encode key v).length log

variable {es fs : List (Observation CallLog)}

theorem FieldTrace.public (e : Loaded l a) {b : Invocation} {l' : Load .linuxRV}
    (f : Loaded l' b) (same : a.b = b.b)
    (h : FieldTrace a k key v off es) (d : FieldTrace b k key v off fs) : es = fs := by
  obtain ⟨log,r,rfl⟩ := h
  obtain ⟨other,q,rfl⟩ := d
  have dest := r.unique q same (by rw [e.resumeAddress,f.resumeAddress,same])
  rw [dest,same]

theorem FieldTrace.limit (h : FieldTrace a k key v off es) :
    cost charge es ≤ 645 + 6 * (TPInt.encode key v).length := by
  obtain ⟨log,r,rfl⟩ := h
  rw [emittedCost]
  have := r.limit
  omega

theorem Prepared.fieldRun (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a)
    (saved : wordAt (bytes a s) (field .linuxRV a.b 24) = dest a.b off)
    (fit : off + (TPInt.encode key v).length ≤ 88) :
    ∃ t u es, Route engine .linuxRV a.b (children a) es s u ∧ FieldTrace a k key v off es ∧
      Back a k key v s t ∧
      Copied l a (integerIndex k) (field .linuxRV a.b 40) (TPInt.encode key v) off t u ∧
      packet a.b (bytes a s) (bytes a u) off (TPInt.encode key v) := by
  obtain ⟨t,u,log,route,r,back,c,d⟩ := h.emit e z saved fit
  exact ⟨t,u,_,route,⟨log,r,rfl⟩,back,c,d⟩

end Quic.TPWrite.RISCV64
