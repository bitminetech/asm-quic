import Expected.QuicSetLossTimerRFCARM64ProbeDeadline
import Proofs.QuicSetLossTimerRFCARM64PeriodReturn
import Proofs.QuicSetLossTimerRFCARM64Origin
import Proofs.QuicSetLossTimerRFCARM64Deadline

import Proofs.QuicSetLossTimerRFCARM64Fetch

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod.ARM64 (addr ptr)

theorem joinFetched {p : Program} {s u t : State} {first last : List Event}
    (before : Retired p s first u) (after : Retired p u last t) :
    Retired p s (first ++ last) t := by
  induction before with
  | done => exact after
  | next running fetch stable _ ih => exact .next running fetch stable (ih after)

theorem probe_deadline_equal : ProbeDeadlineExpected := by
  intro path base s image running pc aligned periodReadable clockReadable originReadable
  let period := selectedPeriod s
  let origin := s.mem.read64 (originAddress path s)
  let u := (s.writeReg64 .x0 period).setPC (addr base (path.resume+4))
  let v := (u.writeReg64 (.gpr 9) origin).setPC (addr base path.addition)
  have hu : Retired (program base) s (periodReturnTrace path base s) u :=
    period_return_equal path base s image running pc aligned periodReadable
  have originAddr : originAddress path u = originAddress path s := by
    cases path <;> rfl
  have originEvents : originTrace path base u = originTrace path base s := by
    cases path <;> rfl
  have uRead : u.mem.canRead (originAddress path u) 8 = true := by
    rw [originAddr]
    exact originReadable
  have hv : Retired (program base) u (originTrace path base s) v := by
    cases path
    · have h := origin_equal .inFlight base u image running rfl True.intro uRead
      simpa only [originEvents, originAddr] using h
    · have h := origin_equal .antiDeadlock base u image running rfl
        ⟨aligned, clockReadable rfl⟩ uRead
      simpa only [originEvents, originAddr] using h
  obtain ⟨t, trail, tpc, alive, stack, memory, result, kept⟩ :=
    deadline_segment_equal path base v image running rfl
  have traceEq : Retired (program base) v (computedDeadlineTrace path base origin period) t := by
    simpa only [computedDeadlineTrace] using trail
  refine ⟨t, joinFetched (joinFetched hu hv) traceEq, tpc, alive, stack, memory,
    result, kept 0 (by decide), ?_⟩
  intro reg ne0 ne9
  rw [kept reg ne9]
  simp [v, u, State.writeReg64, State.readReg64, State.setPC, ptr, RegFile.read, RegFile.write,
    ne0, ne9]

end Quic.SetLossTimer.RFC9002.ARM64
