import Proofs.QuicFrameAckARM64Stage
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

def firstStatusLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+260,4,[]⟩]

theorem firstStatusScope (e : Loaded l a) : Scoped os.profile a.b (firstStatusLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 260)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstStatus (e : Loaded l a) {q : Input} {u0 : Arm64.State} {value : Address}
    (act : Active a q u0 260) (code : some (reg u0 0) = some value) :
    ∃ t, Path engine os.profile a.b (firstStatusLog os a.b) u0 t ∧
      Active a q t (if value = 0 then 264 else 280) ∧ bytes t.mem = bytes u0.mem ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 := by
  have v := Option.some.inj code
  have path := at_inst260 e act.frame act.live act.pc
  unfold inst260 at path
  rw [v] at path
  by_cases zero : value = 0
  · rw [if_pos zero] at path ⊢
    let t := {u0 with pc := u0.pc+4}
    have pc : t.pc = a.b.entry+264 := by
      change u0.pc+4 = _
      rw [act.pc,BitVec.add_assoc];rfl
    exact ⟨t,path,⟨act.frame,pc,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [if_neg zero] at path ⊢
    let t := {u0 with pc := u0.pc+20}
    have pc : t.pc = a.b.entry+280 := by
      change u0.pc+20 = _
      rw [act.pc,BitVec.add_assoc];rfl
    exact ⟨t,path,⟨act.frame,pc,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

def firstPointerLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+288,4,[]⟩]

theorem firstPointerScope (e : Loaded l a) : Scoped os.profile a.b (firstPointerLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 288)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstPointer (e : Loaded l a) {q : Input} {u0 : Arm64.State} {value : Address}
    (act : Active a q u0 288) (code : some (reg u0 0) = some value) :
    ∃ t, Path engine os.profile a.b (firstPointerLog os a.b) u0 t ∧
      Active a q t (if value = 0 then 616 else 292) ∧ bytes t.mem = bytes u0.mem ∧
      reg t 0 = value ∧ reg t 1 = reg u0 1 ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 := by
  have v := Option.some.inj code
  have path := at_inst288 e act.frame act.live act.pc
  unfold inst288 at path
  rw [v] at path
  by_cases zero : value = 0
  · rw [if_pos zero] at path ⊢
    let t := {u0 with pc := u0.pc+328}
    have pc : t.pc = a.b.entry+616 := by
      change u0.pc+328 = _
      rw [act.pc,BitVec.add_assoc];rfl
    exact ⟨t,path,⟨act.frame,pc,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,v,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [if_neg zero] at path ⊢
    let t := {u0 with pc := u0.pc+4}
    have pc : t.pc = a.b.entry+292 := by
      change u0.pc+4 = _
      rw [act.pc,BitVec.add_assoc];rfl
    exact ⟨t,path,⟨act.frame,pc,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,v,rfl,rfl,rfl,rfl,rfl,rfl⟩

def extraStatusLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+408,4,[]⟩]

theorem extraStatusScope (e : Loaded l a) : Scoped os.profile a.b (extraStatusLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 408)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem extraStatus (e : Loaded l a) {q : Input} {u0 : Arm64.State} {value : Address}
    (act : Active a q u0 408) (code : some (reg u0 0) = some value) :
    ∃ t, Path engine os.profile a.b (extraStatusLog os a.b) u0 t ∧
      Active a q t (if value = 0 then 412 else 424) ∧ bytes t.mem = bytes u0.mem ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 := by
  have v := Option.some.inj code
  have path := at_inst408 e act.frame act.live act.pc
  unfold inst408 at path
  rw [v] at path
  by_cases zero : value = 0
  · rw [if_pos zero] at path ⊢
    let t := {u0 with pc := u0.pc+4}
    have pc : t.pc = a.b.entry+412 := by
      change u0.pc+4 = _
      rw [act.pc,BitVec.add_assoc];rfl
    exact ⟨t,path,⟨act.frame,pc,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [if_neg zero] at path ⊢
    let t := {u0 with pc := u0.pc+16}
    have pc : t.pc = a.b.entry+424 := by
      change u0.pc+16 = _
      rw [act.pc,BitVec.add_assoc];rfl
    exact ⟨t,path,⟨act.frame,pc,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

def extraPointerLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+428,4,[]⟩]

theorem extraPointerScope (e : Loaded l a) : Scoped os.profile a.b (extraPointerLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 428)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem extraPointer (e : Loaded l a) {q : Input} {u0 : Arm64.State} {value : Address}
    (act : Active a q u0 428) (code : some (reg u0 0) = some value) :
    ∃ t, Path engine os.profile a.b (extraPointerLog os a.b) u0 t ∧
      Active a q t (if value = 0 then 616 else 432) ∧ bytes t.mem = bytes u0.mem ∧
      reg t 0 = value ∧ reg t 1 = reg u0 1 ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 := by
  have v := Option.some.inj code
  have path := at_inst428 e act.frame act.live act.pc
  unfold inst428 at path
  rw [v] at path
  by_cases zero : value = 0
  · rw [if_pos zero] at path ⊢
    let t := {u0 with pc := u0.pc+188}
    have pc : t.pc = a.b.entry+616 := by
      change u0.pc+188 = _
      rw [act.pc,BitVec.add_assoc];rfl
    exact ⟨t,path,⟨act.frame,pc,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,v,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [if_neg zero] at path ⊢
    let t := {u0 with pc := u0.pc+4}
    have pc : t.pc = a.b.entry+432 := by
      change u0.pc+4 = _
      rw [act.pc,BitVec.add_assoc];rfl
    exact ⟨t,path,⟨act.frame,pc,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,v,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Quic.FrameAck.ARM64
