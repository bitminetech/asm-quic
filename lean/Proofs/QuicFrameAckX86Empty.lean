import Proofs.QuicFrameAckX86Tests
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86FirstSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def firstEmptyLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+330,2,[]⟩,
   ⟨b.entry+332,2,[]⟩]

theorem firstEmptyScope (e : Loaded l a) : Scoped os.profile a.b (firstEmptyLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 330)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 332)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstEmpty (e : Loaded l a) {q : Input} {u0 : Cpu}
    (act : Active a q u0 330) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      ((firstEmptyLog os a.b ++ firstPointerLog os a.b).map Observation.step) u0 t ∧
      Active a q t 747 ∧ bytes t.mem = bytes u0.mem := by
  have p0 := act.pc
  have r0 := at_inst330 (s := u0) e act.frame act.live p0
  simp only [observe,p0] at r0
  let u1 := inst330 u0
  have p1 : u1.rip = a.b.entry+332 := by
    change u0.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst332 (s := u1) e act.frame act.live p1
  simp only [observe,p1] at r1
  let u2 := inst332 u1
  have p2 : u2.rip = a.b.entry+334 := by
    change u1.rip+2 = _
    rw [p1,BitVec.add_assoc];rfl
  have ready : Active a q u2 334 :=
    ⟨act.frame,p2,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩
  obtain ⟨t,check,done,same,_⟩ := firstPointer e ready (value := 0) rfl
  rw [if_pos rfl] at done
  have path : Path engine os.profile a.b (firstEmptyLog os a.b) u0 u2 := r0.append (r1)
  exact ⟨t,.block (path.append check) ((firstEmptyScope e).append (firstPointerScope e)),done,same⟩

def extraEmptyLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+498,2,[]⟩]

theorem extraEmptyScope (e : Loaded l a) : Scoped os.profile a.b (extraEmptyLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 498)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem extraEmpty (e : Loaded l a) {q : Input} {u0 : Cpu}
    (act : Active a q u0 498) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      ((extraEmptyLog os a.b ++ extraPointerLog os a.b).map Observation.step) u0 t ∧
      Active a q t 747 ∧ bytes t.mem = bytes u0.mem := by
  have p0 := act.pc
  have r0 := at_inst498 (s := u0) e act.frame act.live p0
  simp only [observe,p0] at r0
  let u1 := inst498 u0
  have p1 : u1.rip = a.b.entry+500 := by
    change u0.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  have ready : Active a q u1 500 :=
    ⟨act.frame,p1,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩
  obtain ⟨t,check,done,same,_⟩ := extraPointer e ready (value := 0) rfl
  rw [if_pos rfl] at done
  have path : Path engine os.profile a.b (extraEmptyLog os a.b) u0 u1 := r0
  exact ⟨t,.block (path.append check) ((extraEmptyScope e).append (extraPointerScope e)),done,same⟩

end Quic.FrameAck.X86_64
