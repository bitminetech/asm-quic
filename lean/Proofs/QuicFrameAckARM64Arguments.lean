import Proofs.QuicFrameAckARM64Guards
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

def firstArgumentsLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+244,4,[]⟩,
   ⟨b.entry+248,4,[]⟩,
   ⟨b.entry+252,4,[]⟩]

theorem firstArgumentsScope (e : Loaded l a) : Scoped os.profile a.b (firstArgumentsLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 244)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 248)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 252)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstArguments (e : Loaded l a) {q : Input} {u0 : Arm64.State}
    (act : Active a q u0 244)
    (ptr : reg u0 4 = a.b.slot os.profile) :
    ∃ t, Path engine os.profile a.b (firstArgumentsLog os a.b) u0 t ∧
      Active a q t 256 ∧ bytes t.mem = bytes u0.mem ∧
      reg t 0 = a.b.slot os.profile ∧
      reg t 1 = arg os.profile a.b 8 ∧
      reg t 2 = arg os.profile a.b 16 ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 := by
  have p0 := act.pc
  have r0 := at_inst244 (s := u0) e act.frame act.live p0
  let u1 := inst244 u0
  have p1 : u1.pc = a.b.entry+248 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst248 (s := u1) e act.frame act.live p1
  let u2 := inst248 u1
  have p2 : u2.pc = a.b.entry+252 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst252 (s := u2) e act.frame act.live p2
  let u3 := inst252 u2
  have p3 : u3.pc = a.b.entry+256 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨u3,r0.append (r1.append (r2)),⟨act.frame,p3,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · exact ptr
  · exact congrArg (fun v : Address => v+8) ptr
  · exact congrArg (fun v : Address => v+16) ptr

def extraArgumentsLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+392,4,[]⟩,
   ⟨b.entry+396,4,[]⟩,
   ⟨b.entry+400,4,[]⟩]

theorem extraArgumentsScope (e : Loaded l a) : Scoped os.profile a.b (extraArgumentsLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 392)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 396)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 400)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem extraArguments (e : Loaded l a) {q : Input} {u0 : Arm64.State}
    (act : Active a q u0 392)
    (ptr : reg u0 4 = a.b.slot os.profile) :
    ∃ t, Path engine os.profile a.b (extraArgumentsLog os a.b) u0 t ∧
      Active a q t 404 ∧ bytes t.mem = bytes u0.mem ∧
      reg t 0 = a.b.slot os.profile ∧
      reg t 1 = arg os.profile a.b 16 ∧
      reg t 2 = arg os.profile a.b 24 ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 := by
  have p0 := act.pc
  have r0 := at_inst392 (s := u0) e act.frame act.live p0
  let u1 := inst392 u0
  have p1 : u1.pc = a.b.entry+396 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst396 (s := u1) e act.frame act.live p1
  let u2 := inst396 u1
  have p2 : u2.pc = a.b.entry+400 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst400 (s := u2) e act.frame act.live p2
  let u3 := inst400 u2
  have p3 : u3.pc = a.b.entry+404 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨u3,r0.append (r1.append (r2)),⟨act.frame,p3,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · exact ptr
  · exact congrArg (fun v : Address => v+16) ptr
  · exact congrArg (fun v : Address => v+24) ptr

end Quic.FrameAck.ARM64
