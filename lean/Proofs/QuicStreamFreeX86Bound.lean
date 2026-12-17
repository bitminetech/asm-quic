import Proofs.QuicStreamFreeX86HeapRoom

namespace Quic.StreamFree.X86_64

open Quic.Baseline Quic.StreamFree.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

theorem segment_bounds {profile : Profile} {p : Buffers} {original : Bytes}
    (g : Geometry profile p) (sz : Sizes profile p) (aligned : p.sp.toNat % 8 = 0)
    (r : Resources original p) {pc m op next out}
    (s : Segment r.layout p.extent r.heap.start pc m op next out) :
    Scoped profile p (trace (publicKey r) op) ∧
      (trace (publicKey r) op).length ≤ charge op := by
  have room := r.room
  cases s with
  | enter d =>
    exact ⟨((openLog_scope g sz).append (connLog_scope g sz room)).append
      (enteredLog_scope g sz), by change 24 ≤ 48; decide⟩
  | @empty _ rx done =>
    cases rx
    · exact ⟨sendTest_scope g sz room, by change 3 ≤ 4; decide⟩
    · exact ⟨receiveTest_scope g sz room, by change 3 ≤ 4; decide⟩
  | @pop m rx off rest head link bounds h own =>
    obtain ⟨_, pick⟩ := own
    obtain ⟨safe, limit⟩ := heapLog_safe g sz aligned rx pick
    cases rx
    · refine ⟨(((sendTest_scope g sz room).append (sendRelease_scope g sz room bounds.2.1)).append
        safe).append (sendBack_scope g sz), ?_⟩
      change ((sendTest p r.layout ++ sendRelease p r.layout off ++
        heapLog (heapArgs p false) off (shape h)) ++ sendBack p).length ≤ 2424
      simp only [List.length_append]
      change 3 + 6 + _ + 1 ≤ _
      omega
    · refine ⟨(((receiveTest_scope g sz room).append (receiveRelease_scope g sz room bounds.2.1)).append
        safe).append (receiveBack_scope g sz), ?_⟩
      change ((receiveTest p r.layout ++ receiveRelease p r.layout off ++
        heapLog (heapArgs p true) off (shape h)) ++ receiveBack p).length ≤ 2424
      simp only [List.length_append]
      change 3 + 6 + _ + 1 ≤ _
      omega
  | @index m j d head =>
    have body := ((reverseLog_scope g sz).append (indexLog_scope g sz room)).append
      (compareLog_scope g sz room)
    change Scoped profile p (reverseLog p ++ indexLog p ++ compareLog p r.layout ++
        if j = r.layout.index then replaceHead p r.layout else []) ∧
      (reverseLog p ++ indexLog p ++ compareLog p r.layout ++
        if j = r.layout.index then replaceHead p r.layout else []).length ≤ 48
    split
    · exact ⟨body.append (replaceHead_scope g sz room), by change 21 ≤ 48; decide⟩
    · exact ⟨body.append Scoped.empty, by change 18 ≤ 48; decide⟩
  | @seek m i j d valid link =>
    have body := ((seekLog_scope g sz).append (slotLog_scope g sz room)).append
      (nextLog_scope g sz room valid)
    change Scoped profile p (seekLog p ++ slotLog p ++ nextLog p r.layout i ++
        if j = r.layout.index then replaceNext p r.layout i else retryLog p) ∧
      (seekLog p ++ slotLog p ++ nextLog p r.layout i ++
        if j = r.layout.index then replaceNext p r.layout i else retryLog p).length ≤ 40
    split
    · exact ⟨body.append (replaceNext_scope g sz room valid), by change 23 ≤ 40; decide⟩
    · exact ⟨body.append (retryLog_scope g sz), by change 23 ≤ 40; decide⟩
  | clear => exact ⟨epilogue_scope g sz room, by change 10 ≤ 24; decide⟩

end Quic.StreamFree.X86_64
