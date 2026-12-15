import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Link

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

variable {base want order : Nat}

theorem releaseTail (ok : selection c.d.l.resources = some (want,order,base))
    (h : At c (acquired c.d.a c.d.l.cap base want) 92 s)
    (state : reg s 0 = c.d.b.state) (ptr : reg s 1 = c.d.freeBuffers.offset)
    (rq : HeapFree.Registered.offsetWord (bytes s.mem) c.d.freeBuffers =
      payload c.d.a.historyBlock) :
    ∃ t, Invariant c .success (replacement c.d.l ok).bytes t ∧
      Route c s (cpu c.d.key 92 none :: freeEvents os c.d.key base want order) t ∧
      (freeEvents os c.d.key base want order).length ≤ 2400 := by
  let q := invoke s c.d.b.release (HeapFree.Registered.returnPC c.d.freeLoad)
  obtain ⟨first,ready⟩ := freeCall h
  have stack : q.sp = (c.d.b.stack os.profile).base := by
    rw [stackFrame];exact ready.sp
  have args : releaseBuffers c q = c.d.freeBuffers := by
    unfold releaseBuffers
    rw [show reg q 0 = _ from state,show reg q 1 = _ from ptr,stack,c.data.loaded.releasePC]
    rfl
  obtain ⟨t,out⟩ := runRelease (s := q) rfl ready.live ready.permission ready.view.codeBytes
    args ok ready.view.state rq
  have frame : Frame c t := ready.frame.extend out.frame (fun _ hit => .inl hit)
  have keep : reg t 18 = reg c.s 18 :=
    (out.regs 18 (by decide)).trans ready.platform.1
  exact ⟨t,⟨⟨ready.view.afterRelease out.outside out.result,frame.permits,frame,out.live,
    out.sp.trans ready.sp,out.vec.trans ready.vectors,⟨keep,(out.regs 31 (by decide)).trans ready.platform.2⟩⟩,out.pc.trans (freeLink c).2,trivial⟩,
    first.cons out.run,out.bound⟩


end Quic.HistoryReserve.ARM64
