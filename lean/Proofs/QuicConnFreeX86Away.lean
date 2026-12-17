import Proofs.QuicConnFreeAway
import Proofs.QuicStreamFreeX86Bound

namespace Quic.StreamFree.X86_64

open Quic.Baseline Quic.StreamFree.Registered
open Quic.ConnFree (Gap Avoid)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {profile : Profile} {p : Buffers} {l : Layout} {off i : Nat}

theorem heap_away (g : Geometry profile p) (sz : Sizes profile p)
    (aligned : p.sp.toNat % 8 = 0) (gap : Gap p) (rx : Bool) (off : Nat) (sh : Shape) :
    Avoid p (heapLog (heapArgs p rx) off sh) := by
  unfold heapLog
  split
  · rename_i valid
    obtain ⟨m, h, b, _, found, eq⟩ := Classical.choose_spec valid
    rw [eq]
    obtain ⟨member, live, _⟩ := Quic.HeapFree.allocatedBlock_spec found
    have grant := (nested g sz aligned rx).leases g
    have permitted := Quic.HeapFree.X86_64.release_scope grant member live
    intro e he
    exact gap.heapStep (n := Quic.HeapFree.X86_64.image.length) (by decide)
      (permitted e he).1
  · exact Avoid.nil

private theorem connLog_away (gap : Gap p) : Avoid p (connLog p l) := by
  refine Avoid.cons (Gap.step gap.conn (d := 0) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.conn (d := 3) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.conn (d := 10) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.conn (d := 13) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.conn (d := 16) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.conn (d := 18) (by decide)) ?_
  exact Avoid.nil

private theorem indexLog_away (gap : Gap p) : Avoid p (indexLog p) := by
  refine Avoid.cons (Gap.step gap.index (d := 0) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.index (d := 3) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.index (d := 6) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.index (d := 13) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.index (d := 17) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.index (d := 20) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.index (d := 22) (by decide)) ?_
  exact Avoid.nil

private theorem slotLog_away (gap : Gap p) : Avoid p (slotLog p) := by
  refine Avoid.cons (Gap.step gap.slot (d := 0) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.slot (d := 3) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.slot (d := 7) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.slot (d := 11) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.slot (d := 15) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.slot (d := 18) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.slot (d := 21) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.slot (d := 23) (by decide)) ?_
  exact Avoid.nil

private theorem openLog_away : Avoid p ((openLog p).tail) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 1) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 2) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 4) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 6) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 8) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 10) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 14) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 17) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 20) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 24) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 27) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 31) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 38) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 43) (by decide)) ?_
  exact Avoid.nil

private theorem enteredLog_away : Avoid p (enteredLog p) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 48) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 53) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 57) (by decide)) ?_
  exact Avoid.nil

private theorem sendTest_away : Avoid p (sendTest p l) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 60) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 64) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 67) (by decide)) ?_
  exact Avoid.nil

private theorem sendRelease_away : Avoid p (sendRelease p l off) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 69) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 73) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 77) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 82) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 87) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 90) (by decide)) ?_
  exact Avoid.nil

private theorem sendBack_away : Avoid p (sendBack p) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 95) (by decide)) ?_
  exact Avoid.nil

private theorem receiveTest_away : Avoid p (receiveTest p l) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 97) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 104) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 107) (by decide)) ?_
  exact Avoid.nil

private theorem receiveRelease_away : Avoid p (receiveRelease p l off) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 109) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 113) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 120) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 125) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 130) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 133) (by decide)) ?_
  exact Avoid.nil

private theorem receiveBack_away : Avoid p (receiveBack p) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 138) (by decide)) ?_
  exact Avoid.nil

private theorem reverseLog_away : Avoid p (reverseLog p) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 140) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 143) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 146) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 151) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 158) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 163) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 168) (by decide)) ?_
  exact Avoid.nil

private theorem compareLog_away : Avoid p (compareLog p l) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 173) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 178) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 186) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 189) (by decide)) ?_
  exact Avoid.nil

private theorem replaceHead_away : Avoid p (replaceHead p l) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 191) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 195) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 203) (by decide)) ?_
  exact Avoid.nil

private theorem seekLog_away : Avoid p (seekLog p) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 205) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 209) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 211) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 214) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 219) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 226) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 231) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 236) (by decide)) ?_
  exact Avoid.nil

private theorem nextLog_away : Avoid p (nextLog p l i) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 241) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 246) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 250) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 254) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 257) (by decide)) ?_
  exact Avoid.nil

private theorem replaceNext_away : Avoid p (replaceNext p l i) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 264) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 268) (by decide)) ?_
  exact Avoid.nil

private theorem retryLog_away : Avoid p (retryLog p) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 259) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 262) (by decide)) ?_
  exact Avoid.nil

private theorem epilogue_away : Avoid p (epilogue p l) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 272) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 279) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 281) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 285) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 287) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 289) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 291) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 293) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 294) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 295) (by decide)) ?_
  exact Avoid.nil


theorem pops_away (key : Public) (g : Geometry profile key.buffers) (sz : Sizes profile key.buffers)
    (align : key.buffers.sp.toNat % 8 = 0) (gap : Gap key.buffers)
    (rx : Bool) (sh : Shape) (xs : List Nat) :
    Avoid key.buffers ((pops key.buffers.extent rx sh xs).flatMap (trace key)) := by
  induction xs generalizing sh with
  | nil =>
    rw [pops, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    cases rx
    · exact sendTest_away
    · exact receiveTest_away
  | cons off rest ih =>
    rw [pops, List.flatMap_cons]
    apply Avoid.append _ (ih _)
    have heap := heap_away g sz align gap rx off sh
    cases rx
    · exact ((sendTest_away.append sendRelease_away).append heap).append sendBack_away
    · exact ((receiveTest_away.append receiveRelease_away).append heap).append receiveBack_away

theorem head_away (key : Public) (g : Geometry profile key.buffers) (sz : Sizes profile key.buffers)
    (align : key.buffers.sp.toNat % 8 = 0) (gap : Gap key.buffers)
    (head : key.layout.prior = []) :
    Avoid key.buffers ((operations key).flatMap (trace key)).tail := by
  unfold operations schedule
  rw [head, scan]
  simp only [List.headD_nil, List.flatMap_cons, List.flatMap_append, List.flatMap_nil,
    List.append_nil]
  have enter : Avoid key.buffers (trace key .enter).tail :=
    (openLog_away.append (connLog_away gap)).append enteredLog_away
  have unlink : Avoid key.buffers (trace key (.index key.layout.index)) := by
    simp only [trace, if_pos rfl]
    exact ((reverseLog_away.append (indexLog_away gap)).append compareLog_away).append replaceHead_away
  exact enter.append ((pops_away key g sz align gap _ _ _).append
    ((pops_away key g sz align gap _ _ _).append (unlink.append epilogue_away)))

end Quic.StreamFree.X86_64
