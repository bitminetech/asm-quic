import Proofs.QuicTPWriteARM64Emit

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

/-- The trace fixes the actual nested execution and the public reload and copy addresses. -/
def FieldTrace (a : Invocation os) (k : Fin 6) (key v : EthLib.Networking.Quic.Varint)
    (off : Nat) (es : List (Observation CallLog)) : Prop :=
  ∃ log, Reports a k key v log ∧
    es = emittedTrace os.profile a.b k off (TPInt.encode key v).length log

variable {es fs : List (Observation CallLog)}

theorem FieldTrace.public (e : Loaded l a) {b : Invocation os} {l' : Load os.profile}
    (f : Loaded l' b) (same : a.b = b.b)
    (h : FieldTrace a k key v off es) (d : FieldTrace b k key v off fs) : es = fs := by
  obtain ⟨log,r,rfl⟩ := h
  obtain ⟨other,q,rfl⟩ := d
  have dest := r.unique q same (by rw [e.resumeAddress,f.resumeAddress,same])
  rw [dest,same]

theorem FieldTrace.limit (h : FieldTrace a k key v off es) :
    cost charge es ≤ 773 + 4 * (TPInt.encode key v).length := by
  obtain ⟨log,r,rfl⟩ := h
  rw [emittedCost]
  have := r.limit
  omega

theorem Prepared.fieldRun (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a)
    (saved : wordAt (bytes s.mem) (field os.profile a.b 24) = dest a.b off)
    (fit : off + (TPInt.encode key v).length ≤ 88) :
    ∃ t u es, Route engine os.profile a.b (children a) es s u ∧ FieldTrace a k key v off es ∧
      Back a k key v s t ∧
      Copied a (integerIndex k) (field os.profile a.b 40) (TPInt.encode key v) off t u ∧
      packet a.b (bytes s.mem) (bytes u.mem) off (TPInt.encode key v) := by
  obtain ⟨t,u,log,route,r,back,c,d⟩ := h.emit e z saved fit
  exact ⟨t,u,_,route,⟨log,r,rfl⟩,back,c,d⟩

end Quic.TPWrite.ARM64
