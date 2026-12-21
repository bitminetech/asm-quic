import Proofs.QuicFrameAckARM64CopyBytes
import Proofs.QuicFrameAckARM64DelaySites
import Proofs.QuicFrameAckARM64FirstSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def firstGuardLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+176,4,[]⟩,
   ⟨b.entry+180,4,[]⟩,
   ⟨b.entry+184,4,[]⟩,
   ⟨b.entry+188,4,[]⟩]

theorem firstGuardScope (e : Loaded l a) : Scoped os.profile a.b (firstGuardLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 176)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 180)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 184)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 188)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstGuard (e : Loaded l a) {q : Input} {u0 : Arm64.State} {cur last : Address}
    (act : Active a q u0 176)
    (cursor : reg u0 20 = cur) (stop : reg u0 21 = last) :
    ∃ t, Path engine os.profile a.b (firstGuardLog os a.b) u0 t ∧
      Active a q t (if last.toNat ≤ cur.toNat then 280 else 192) ∧
      bytes t.mem = bytes u0.mem ∧
      reg t 0 = cur ∧ reg t 1 = last ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 := by
  have p0 := act.pc
  have r0 := at_inst176 (s := u0) e act.frame act.live p0
  let u1 := inst176 u0
  have p1 : u1.pc = a.b.entry+180 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst180 (s := u1) e act.frame act.live p1
  let u2 := inst180 u1
  have p2 : u2.pc = a.b.entry+184 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst184 (s := u2) e act.frame act.live p2
  let u3 := inst184 u2
  have p3 : u3.pc = a.b.entry+188 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst188 (s := u3) e act.frame act.live p3
  have cmp : ConditionHolds .CS u3.pstate = decide (last.toNat ≤ cur.toNat) := by
    rw [← cursor,← stop]
    exact unsignedCarry _ _
  simp only [inst188,cmp,decide_eq_true_eq] at r3
  by_cases take : last.toNat ≤ cur.toNat
  · rw [if_pos take] at r3 ⊢
    have tgt : u3.pc+92 = a.b.entry+280 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r3
    exact ⟨_,r0.append (r1.append (r2.append (r3))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,cursor,stop,rfl,rfl,rfl,rfl,rfl⟩
  · rw [if_neg take] at r3 ⊢
    have tgt : u3.pc+4 = a.b.entry+192 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r3
    exact ⟨_,r0.append (r1.append (r2.append (r3))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,cursor,stop,rfl,rfl,rfl,rfl,rfl⟩

def extraGuardLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+324,4,[]⟩,
   ⟨b.entry+328,4,[]⟩,
   ⟨b.entry+332,4,[]⟩,
   ⟨b.entry+336,4,[]⟩]

theorem extraGuardScope (e : Loaded l a) : Scoped os.profile a.b (extraGuardLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 324)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 328)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 332)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 336)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem extraGuard (e : Loaded l a) {q : Input} {u0 : Arm64.State} {cur last : Address}
    (act : Active a q u0 324)
    (cursor : reg u0 20 = cur) (stop : reg u0 21 = last) :
    ∃ t, Path engine os.profile a.b (extraGuardLog os a.b) u0 t ∧
      Active a q t (if last.toNat ≤ cur.toNat then 424 else 340) ∧
      bytes t.mem = bytes u0.mem ∧
      reg t 0 = cur ∧ reg t 1 = last ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 := by
  have p0 := act.pc
  have r0 := at_inst324 (s := u0) e act.frame act.live p0
  let u1 := inst324 u0
  have p1 : u1.pc = a.b.entry+328 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst328 (s := u1) e act.frame act.live p1
  let u2 := inst328 u1
  have p2 : u2.pc = a.b.entry+332 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst332 (s := u2) e act.frame act.live p2
  let u3 := inst332 u2
  have p3 : u3.pc = a.b.entry+336 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst336 (s := u3) e act.frame act.live p3
  have cmp : ConditionHolds .CS u3.pstate = decide (last.toNat ≤ cur.toNat) := by
    rw [← cursor,← stop]
    exact unsignedCarry _ _
  simp only [inst336,cmp,decide_eq_true_eq] at r3
  by_cases take : last.toNat ≤ cur.toNat
  · rw [if_pos take] at r3 ⊢
    have tgt : u3.pc+88 = a.b.entry+424 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r3
    exact ⟨_,r0.append (r1.append (r2.append (r3))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,cursor,stop,rfl,rfl,rfl,rfl,rfl⟩
  · rw [if_neg take] at r3 ⊢
    have tgt : u3.pc+4 = a.b.entry+340 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r3
    exact ⟨_,r0.append (r1.append (r2.append (r3))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩,rfl,cursor,stop,rfl,rfl,rfl,rfl,rfl⟩

end Quic.FrameAck.ARM64
