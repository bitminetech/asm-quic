import Expected.QuicUnprotectARM64Return
import Proofs.QuicUnprotectFail
import Proofs.QuicUnprotectARM64Guard

namespace Quic.Unprotect.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}

theorem failure (e : Entry os base s) (bad : ¬(pointers s).fits) (h : Reject base s t) :
    ∃ out, Path (win os) base t (restoreLog base (stack s)) out ∧ Returned s out 3 := by
  obtain ⟨out,run,mem,sp,pc,live,rv,nv⟩ := restorePath e h.1
  refine ⟨out,run,live,pc,sp,nv,rv.trans h.2.1,?_⟩
  rw [mem]
  apply rejected e.buffers bad
  intro a away
  unfold Memory.read8
  rw [h.2.2.unchanged _ (e.off.mpr away)]

#print axioms failure
end Quic.Unprotect.ARM64
