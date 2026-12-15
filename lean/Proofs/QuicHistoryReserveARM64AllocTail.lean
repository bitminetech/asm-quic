import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64ReleaseBlock

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

theorem allocTail (h : At c c.d.a.readByte 60 s)
    (state : reg s 0 = c.d.b.state) (ptr : reg s 1 = c.d.allocBuffers.requested)
    (outPtr : reg s 2 = c.d.allocBuffers.payload)
    (r1 : reg s 27 = c.d.b.state)
    (r2 : reg s 21 = Offset c.d.b.state (c.d.key.g.trailer))
    (r3 : reg s 22 = BitVec.ofNat 64 (c.d.key.g.old))
    (r4 : reg s 24 = BitVec.ofNat 64 (c.d.key.g.count))
    (r5 : reg s 25 = Offset c.d.b.state (c.d.key.g.source))
    (rq : HeapAlloc.Registered.requestWord (bytes s.mem) c.d.allocBuffers =
      requestBytes c.d.a) :
    ∃ t, Invariant c .allocated ((response c.d.a).after c.d.a.readByte) t ∧
      Route c s (cpu c.d.key 60 none :: allocEvents os c.d.key) t ∧
      (allocEvents os c.d.key).length ≤ 1400 := by
  let q := invoke s c.d.b.allocator (HeapAlloc.Registered.returnPC c.d.allocLoad)
  obtain ⟨first,ready⟩ := allocCall h
  have args : HeapAlloc.ARM64.buffers c.d.allocLoad.actualEntry (allocInvocation c q) =
      c.d.allocBuffers := by
    simp only [HeapAlloc.ARM64.buffers,allocInvocation,c.data.loaded.allocatorPC]
    change HeapAlloc.Registered.Buffers.mk _ (reg q 0) (reg q 1) (reg q 2) q.sp _ _ = _
    rw [show reg q 0 = _ from state,show reg q 1 = _ from ptr,show reg q 2 = _ from outPtr,spIs ready]
    rfl
  obtain ⟨t,out⟩ := runAllocator (s := q) rfl ready.live ready.permission ready.view.codeBytes
    args ready.view.state rq
  have frame : Frame c t := by
    apply ready.frame.extend out.frame
    intro v hit
    rcases hit with ram|stack
    · exact .inl ram
    · right
      rw [← stackFrame os]
      have bound := argBounds os.profile
      exact (slotWithin c.d (i := argumentOffset os.profile + 8) (by omega)).contains stack
  have keep (r : BitVec 5) (hi : 18 ≤ r.toNat) (ne : r ≠ 31#5) : reg t r = reg q r := by
    simp [reg,HeapAlloc.ARM64.reg,State.readReg64,ne,out.regs r hi]
  refine ⟨t,⟨⟨ready.view.afterAlloc out.memory out.result,frame.permits,frame,out.live.trans ready.live,
    out.sp.trans ready.sp,out.vec.trans ready.vectors,⟨(keep 18 (by decide) (by decide)).trans ready.platform.1,
      (out.regs 31 (by decide)).trans ready.platform.2⟩⟩,
    out.pc.trans (allocLink c).2,?_,?_,?_,?_,?_,out.payload⟩,first.cons out.run,out.bound⟩
  · exact (keep 27 (by decide) (by decide)).trans r1
  · exact (keep 21 (by decide) (by decide)).trans r2
  · exact (keep 22 (by decide) (by decide)).trans r3
  · exact (keep 24 (by decide) (by decide)).trans r4
  · exact (keep 25 (by decide) (by decide)).trans r5


end Quic.HistoryReserve.ARM64
