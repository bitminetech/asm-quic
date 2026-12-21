import Proofs.QuicConnTellARM64NextSlot
import Proofs.QuicConnTellVisitWords

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}

open Quic.StreamFree.Registered (wordAt)
variable {i : Nat} {v : Address} {m : Bytes} {slots : List (Nat × Address)}

def saveOffsetLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+340,4,[]⟩,
   ⟨b.entry+344,4,[(.write,scratchAt p b 16,8)]⟩]

theorem saveOffsetScope (e : Loaded l a) : Scoped os.profile a.b (saveOffsetLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 340)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 344)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,scratchAt os.profile a.b 16,8)) (g.cellWrite (inputFit _)))) ?_
  exact .empty

theorem saveOffset (e : Loaded l a) (act : Active a s 340)
    (ptr : reg s 20 = v)
    (bank : Installed os.profile a.b m (bytes s.mem) ((sharedOffset os.profile+24,streamWord a.b i)::slots))
    (fresh : VisitSpace os.profile slots) :
    ∃ t, Path engine os.profile a.b (saveOffsetLog os.profile a.b) s t ∧
      Active a t 348 ∧ reg t 20 = v ∧
      Installed os.profile a.b m (bytes t.mem) (pairSlots os.profile a.b i slots) := by
  have g := e.geometry
  let u0 := s
  have addr : s.sp+112 = cell os.profile a.b (sharedOffset os.profile+16) := by
    rw [act.sp];cases os <;> rfl
  have p0 : u0.pc = a.b.entry+340 := act.pc
  have wr := g.cellWrite (inputFit os.profile)
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have can := act.frame.write e _ _ wr
  rw [← addr] at can
  have r0 := at_inst340 (s := u0) e act.frame act.live p0
  let u1 := inst340 u0
  change Path engine os.profile a.b [⟨a.b.entry+340,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+344 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst344 (s := u1) e act.frame act.live p1 al can
  let u2 := inst344 u1
  change Path engine os.profile a.b [⟨a.b.entry+344,4,[(.write,s.sp+112,8)]⟩] u1 u2 at r1
  rw [addr] at r1
  have p2 : u2.pc = a.b.entry+348 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have val : reg u1 9 = StreamFree.word a.b.layout.conn := by
    change reg s 19 - reg s 27 = _
    rw [act.connection,act.arena,arenaDelta]
  obtain ⟨fr,store⟩ := store_at e (s := s) act.frame (t := u2) (w := StreamFree.word a.b.layout.conn) wr
    (by rw [← addr,← val];rfl)
  exact ⟨u2,r0.append r1,⟨fr,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,ptr,
    bank.pair g fresh store⟩

def saveReserveLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+348,4,[(.read,b.reserve,8)]⟩,
   ⟨b.entry+352,4,[(.write,scratchAt p b 32,8)]⟩]

theorem saveReserveScope (e : Loaded l a) : Scoped os.profile a.b (saveReserveLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 348)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.reserve,8)) (g.reserveRead))) ?_
  refine Scoped.cons (g.observed (d := 352)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,scratchAt os.profile a.b 32,8)) (g.cellWrite (reserveFit _)))) ?_
  exact .empty

theorem saveReserve (e : Loaded l a) (act : Active a s 348)
    (ptr : reg s 20 = v)
    (bank : Installed os.profile a.b m (bytes s.mem) (pairSlots os.profile a.b i slots))
    (fresh : VisitSpace os.profile slots) :
    ∃ t, Path engine os.profile a.b (saveReserveLog os.profile a.b) s t ∧
      Active a t 356 ∧ reg t 20 = v ∧
      Installed os.profile a.b m (bytes t.mem) (visitSlots os.profile a.b m i slots) := by
  have g := e.geometry
  let u0 := s
  have addr : s.sp+128 = cell os.profile a.b (sharedOffset os.profile+32) := by
    rw [act.sp];cases os <;> rfl
  have p0 : u0.pc = a.b.entry+348 := act.pc
  have wr := g.cellWrite (reserveFit os.profile)
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have can := act.frame.write e _ _ wr
  rw [← addr] at can
  have rd := act.frame.read e _ _ g.reserveRead
  rw [← act.reserve] at rd
  have r0 := at_inst348 (s := u0) e act.frame act.live p0 rd
  let u1 := inst348 u0
  change Path engine os.profile a.b [⟨a.b.entry+348,4,[(.read,reg s 21,8)]⟩] u0 u1 at r0
  rw [act.reserve] at r0
  have p1 : u1.pc = a.b.entry+352 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst352 (s := u1) e act.frame act.live p1 al can
  let u2 := inst352 u1
  change Path engine os.profile a.b [⟨a.b.entry+352,4,[(.write,s.sp+128,8)]⟩] u1 u2 at r1
  rw [addr] at r1
  have p2 : u2.pc = a.b.entry+356 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have val : reg u1 9 = wordAt (bytes s.mem) a.b.reserve := by
    change s.mem.read64 (reg s 21) = _
    rw [act.reserve,read_word _ a.b.reserve g.reserveWord]
  obtain ⟨fr,store⟩ := store_at e (s := s) act.frame (t := u2) (w := wordAt (bytes s.mem) a.b.reserve) wr
    (by rw [← addr,← val];rfl)
  exact ⟨u2,r0.append r1,⟨fr,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,ptr,
    bank.triple g fresh store⟩

end Quic.ConnTell.ARM64
