import Proofs.QuicOnAckARM64GoneBack
import Proofs.QuicOnAckGoneKey

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

variable {t : Arm64.State}
open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)

def GoneShown (os : OS) (b : Buffers) (off : Nat) (m : Bytes) (log : RecordGone.ARM64.History) :=
  ∃ c : RecordGone.ARM64.Invocation os, ∃ l : Load os.profile, ∃ z : RecordGone.ARM64.Deployment l c, ∃ t,
    RecordGone.ARM64.buffers c = goneBuffers os.profile b ∧
    GoneInput os.profile b off m (bytes c.initial.mem) ∧ RecordGone.ARM64.Completed c z log t

theorem AtGone.shown (h : AtGone a m slots v s) (e : Loaded l a)
    {c : RecordGone.ARM64.Invocation os} (ctx : GoneContext a s c)
    {z : RecordGone.ARM64.Deployment (a.calls (Call.retire.index os.profile)) c} {log}
    (done : RecordGone.ARM64.Completed c z log t) :
    GoneShown os a.b v.toNat m log := by
  refine ⟨c,_,z,t,ctx.storage,?_,done⟩
  rw [ctx.initial]
  exact ⟨h.bank.relative e.geometry,(h.bank.request e.geometry).1⟩

theorem GoneShown.equal {b : Buffers} {off : Nat} {u : Bytes} {left right}
    (h : GoneShown os b off m left) (j : GoneShown os b off u right)
    (agree : GoneAgrees os.profile b off m u) : left = right := by
  obtain ⟨c,_,_,_,cx,key,one⟩ := h
  obtain ⟨d,_,_,_,dx,key',two⟩ := j
  apply one.sameTrace two
  unfold RecordGone.ARM64.matching
  rw [cx,dx]
  exact agree _ _ key key'

end Quic.OnAck.ARM64
