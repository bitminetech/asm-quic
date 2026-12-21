import Proofs.QuicFrameAckARM64Tests
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64FirstSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def firstEmptyLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+280,4,[]⟩,
   ⟨b.entry+284,4,[]⟩]

theorem firstEmptyScope (e : Loaded l a) : Scoped os.profile a.b (firstEmptyLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 280)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 284)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstEmpty (e : Loaded l a) {q : Input} {u0 : Arm64.State}
    (act : Active a q u0 280) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c
      ((firstEmptyLog os a.b ++ firstPointerLog os a.b).map Observation.step) u0 t ∧
      Active a q t 616 ∧ bytes t.mem = bytes u0.mem := by
  have p0 := act.pc
  have r0 := at_inst280 (s := u0) e act.frame act.live p0
  let u1 := inst280 u0
  have p1 : u1.pc = a.b.entry+284 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst284 (s := u1) e act.frame act.live p1
  let u2 := inst284 u1
  have p2 : u2.pc = a.b.entry+288 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have ready : Active a q u2 288 :=
    ⟨act.frame,p2,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩
  obtain ⟨t,check,done,same,_⟩ := firstPointer e ready (value := 0) rfl
  rw [if_pos rfl] at done
  have path : Path engine os.profile a.b (firstEmptyLog os a.b) u0 u2 := r0.append (r1)
  exact ⟨t,.block (path.append check) ((firstEmptyScope e).append (firstPointerScope e)),done,same⟩

def extraEmptyLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+424,4,[]⟩]

theorem extraEmptyScope (e : Loaded l a) : Scoped os.profile a.b (extraEmptyLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 424)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem extraEmpty (e : Loaded l a) {q : Input} {u0 : Arm64.State}
    (act : Active a q u0 424) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c
      ((extraEmptyLog os a.b ++ extraPointerLog os a.b).map Observation.step) u0 t ∧
      Active a q t 616 ∧ bytes t.mem = bytes u0.mem := by
  have p0 := act.pc
  have r0 := at_inst424 (s := u0) e act.frame act.live p0
  let u1 := inst424 u0
  have p1 : u1.pc = a.b.entry+428 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have ready : Active a q u1 428 :=
    ⟨act.frame,p1,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩
  obtain ⟨t,check,done,same,_⟩ := extraPointer e ready (value := 0) rfl
  rw [if_pos rfl] at done
  have path : Path engine os.profile a.b (extraEmptyLog os a.b) u0 u1 := r0
  exact ⟨t,.block (path.append check) ((extraEmptyScope e).append (extraPointerScope e)),done,same⟩

end Quic.FrameAck.ARM64
