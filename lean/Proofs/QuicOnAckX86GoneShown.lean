import Proofs.QuicOnAckX86GoneBack
import Proofs.QuicOnAckGoneKey

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

variable {t : Cpu}
open Quic.StreamAdvance.X86_64 (MemoryFrame bytes_address)

def GoneShown (os : OS) (b : Buffers) (off : Nat) (m : Bytes) (log : RecordGone.X86_64.History) :=
  ∃ c : RecordGone.X86_64.Invocation os, ∃ l : Load os.profile, ∃ z : RecordGone.X86_64.Deployment l c, ∃ t,
    RecordGone.X86_64.buffers c = goneBuffers os.profile b ∧
    GoneInput os.profile b off m (bytes c.initial.mem) ∧ RecordGone.X86_64.Completed c z log t

theorem AtGone.shown (h : AtGone a m slots v s) (e : Loaded l a)
    {c : RecordGone.X86_64.Invocation os} (ctx : GoneContext a s c)
    {z : RecordGone.X86_64.Deployment (a.calls (Call.retire.index os.profile)) c} {log}
    (done : RecordGone.X86_64.Completed c z log t) :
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
  unfold RecordGone.X86_64.matching
  rw [cx,dx]
  exact agree _ _ key key'

end Quic.OnAck.X86_64
