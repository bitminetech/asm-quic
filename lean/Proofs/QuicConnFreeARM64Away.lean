import Proofs.QuicConnFreeAway
import Proofs.QuicStreamFreeARM64Bound

namespace Quic.StreamFree.ARM64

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
    have permitted := Quic.HeapFree.ARM64.release_scope grant member live
    intro e he
    exact gap.heapStep (n := Quic.HeapFree.ARM64.image.length) (by decide)
      (permitted e he).1
  · exact Avoid.nil

private theorem connLog_away (gap : Gap p) : Avoid p (connLog p l) := by
  refine Avoid.cons (Gap.step gap.conn (d := 0) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.conn (d := 4) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.conn (d := 8) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.conn (d := 12) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.conn (d := 16) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.conn (d := 20) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.conn (d := 24) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.conn (d := 28) (by decide)) ?_
  exact Avoid.nil

private theorem indexLog_away (gap : Gap p) : Avoid p (indexLog p) := by
  refine Avoid.cons (Gap.step gap.index (d := 0) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.index (d := 4) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.index (d := 8) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.index (d := 12) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.index (d := 16) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.index (d := 20) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.index (d := 24) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.index (d := 28) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.index (d := 32) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.index (d := 36) (by decide)) ?_
  exact Avoid.nil

private theorem slotLog_away (gap : Gap p) : Avoid p (slotLog p) := by
  refine Avoid.cons (Gap.step gap.slot (d := 0) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.slot (d := 4) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.slot (d := 8) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.slot (d := 12) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.slot (d := 16) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.slot (d := 20) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.slot (d := 24) (by decide)) ?_
  refine Avoid.cons (Gap.step gap.slot (d := 28) (by decide)) ?_
  exact Avoid.nil

private theorem openLog_away : Avoid p ((openLog p).tail) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 4) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 8) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 12) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 16) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 20) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 24) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 28) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 32) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 36) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 40) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 44) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 48) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 52) (by decide)) ?_
  exact Avoid.nil

private theorem enteredLog_away : Avoid p (enteredLog p) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 56) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 60) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 64) (by decide)) ?_
  exact Avoid.nil

private theorem sendTest_away : Avoid p (sendTest p l) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 68) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 72) (by decide)) ?_
  exact Avoid.nil

private theorem sendRelease_away : Avoid p (sendRelease p l off) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 76) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 80) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 84) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 88) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 92) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 96) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 100) (by decide)) ?_
  exact Avoid.nil

private theorem sendBack_away : Avoid p (sendBack p) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 104) (by decide)) ?_
  exact Avoid.nil

private theorem receiveTest_away : Avoid p (receiveTest p l) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 108) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 112) (by decide)) ?_
  exact Avoid.nil

private theorem receiveRelease_away : Avoid p (receiveRelease p l off) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 116) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 120) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 124) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 128) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 132) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 136) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 140) (by decide)) ?_
  exact Avoid.nil

private theorem receiveBack_away : Avoid p (receiveBack p) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 144) (by decide)) ?_
  exact Avoid.nil

private theorem reverseLog_away : Avoid p (reverseLog p) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 148) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 152) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 156) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 160) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 164) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 168) (by decide)) ?_
  exact Avoid.nil

private theorem compareLog_away : Avoid p (compareLog p l) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 172) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 176) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 180) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 184) (by decide)) ?_
  exact Avoid.nil

private theorem replaceHead_away : Avoid p (replaceHead p l) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 188) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 192) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 196) (by decide)) ?_
  exact Avoid.nil

private theorem seekLog_away : Avoid p (seekLog p) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 200) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 204) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 208) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 212) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 216) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 220) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 224) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 228) (by decide)) ?_
  exact Avoid.nil

private theorem nextLog_away : Avoid p (nextLog p l i) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 232) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 236) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 240) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 244) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 248) (by decide)) ?_
  exact Avoid.nil

private theorem replaceNext_away : Avoid p (replaceNext p l i) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 252) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 256) (by decide)) ?_
  exact Avoid.nil

private theorem epilogue_away : Avoid p (epilogue p l) := by
  refine Avoid.cons (Avoid.localStep p.entry (d := 260) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 264) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 268) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 272) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 276) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 280) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 284) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 288) (by decide)) ?_
  refine Avoid.cons (Avoid.localStep p.entry (d := 292) (by decide)) ?_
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

end Quic.StreamFree.ARM64
