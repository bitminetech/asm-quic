import Proofs.QuicPacketBuildARM64PutSites
import Proofs.QuicPacketBuildPutStage

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

variable {j : VarField} {m : Bytes} {n : Address} {xs : List (Nat × Address)}

def stageRetryLog (pr : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+260,4,[(.write,cell pr b 0,8)]⟩,
   ⟨b.entry+264,4,[]⟩,
   ⟨b.entry+268,4,[(.write,cell pr b 8,8)]⟩,
   ⟨b.entry+272,4,[(.write,cell pr b 32,8)]⟩,
   ⟨b.entry+276,4,[]⟩,
   ⟨b.entry+280,4,[]⟩,
   ⟨b.entry+284,4,[]⟩]

theorem stageRetryScope (e : Loaded l a) : Scoped os.profile a.b (stageRetryLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 260)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 0,8)) (g.cellWrite (i := 0) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 264)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 268)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,8)) (g.cellWrite (i := 8) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 272)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8)) (g.cellWrite (i := 32) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 276)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 280)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 284)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem stageRetry (e : Loaded l a) (h : Active a s 260 n)
    (bank : Installed os.profile a.b m (bytes s.mem) xs) (room : putRoom os.profile xs)
    {dst : Address} (dest : reg s 0 = dst)
    (sprec : reg s 26 = a.b.sprec) (token : reg s 25 = BitVec.ofNat 64 (retryCount a.b))
    (num : reg s 1 = (VarField.retry.number a.b).toBitVec) :
    ∃ t, Path engine os.profile a.b (stageRetryLog os.profile a.b) s t ∧
      BeforePut a m n (putSaved os.profile dst xs) .retry t := by
  have g := e.geometry
  have p0 : s.pc = a.b.entry + 260 := h.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst260 s
  have wr0 := g.cellWrite (i := 0) (by cases os <;> decide)
  have loc0 : s.sp+0 = cell os.profile a.b 0 := by
    change s.sp+0 = _
    rw [h.sp];rfl
  have r0 := at_inst260 (s := s) e h.frame h.live p0 al (h.frame.write e _ _ (by rw [loc0];exact wr0))
  change Path engine os.profile a.b [⟨a.b.entry+260,4,[(.write,s.sp,8)]⟩] s u1 at r0
  rw [show s.sp = cell os.profile a.b 0 by simpa using loc0] at r0
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := u1) (w := (VarField.retry.number a.b).toBitVec) wr0
    (by rw [← loc0,← num];rfl)
  have p1 : u1.pc = a.b.entry + 264 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst264 u1
  have r1 := at_inst264 (s := u1) e fr0 h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+264,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 268 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst268 u2
  have wr8 := g.cellWrite (i := 8) (by cases os <;> decide)
  have loc8 : u2.sp+8 = cell os.profile a.b 8 := by
    change s.sp+8 = _
    rw [h.sp];rfl
  have r2 := at_inst268 (s := u2) e fr0 h.live p2 al (fr0.write e _ _ (by rw [loc8];exact wr8))
  change Path engine os.profile a.b [⟨a.b.entry+268,4,[(.write,u2.sp+8,8)]⟩] u2 u3 at r2
  rw [loc8] at r2
  obtain ⟨fr8,mem8⟩ := store_at e fr0 (t := u3) (w := 8) wr8
    (by rw [← loc8];rfl)
  have p3 : u3.pc = a.b.entry + 272 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst272 u3
  have wr32 := g.cellWrite (i := 32) (by cases os <;> decide)
  have loc32 : u3.sp+32 = cell os.profile a.b 32 := by
    change s.sp+32 = _
    rw [h.sp];rfl
  have r3 := at_inst272 (s := u3) e fr8 h.live p3 al (fr8.write e _ _ (by rw [loc32];exact wr32))
  change Path engine os.profile a.b [⟨a.b.entry+272,4,[(.write,u3.sp+32,8)]⟩] u3 u4 at r3
  rw [loc32] at r3
  obtain ⟨fr32,mem32⟩ := store_at e fr8 (t := u4) (w := dst) wr32
    (by rw [← loc32,← dest];rfl)
  have p4 : u4.pc = a.b.entry + 276 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst276 u4
  have r4 := at_inst276 (s := u4) e fr32 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+276,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry + 280 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst280 u5
  have r5 := at_inst280 (s := u5) e fr32 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+280,4,[]⟩] u5 u6 at r5
  have p6 : u6.pc = a.b.entry + 284 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst284 u6
  have r6 := at_inst284 (s := u6) e fr32 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+284,4,[]⟩] u6 u7 at r6
  have p7 : u7.pc = a.b.entry + 288 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc];rfl
  have bd : bodyStart os.profile = 0 := by cases os <;> rfl
  have bank' := bank.prepareValue (j := .retry) (dst := dst) (u := bytes u1.mem) (v := bytes u3.mem)
    (w := bytes u4.mem) g room (by rw [VarField.input,localPtr,bd];exact mem0)
    (by rw [VarField.cap,localPtr,bd];exact mem8) (by rw [bd];exact mem32)
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),
    ⟨fr32,p7,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,bank',
    List.mem_cons_of_mem _ (.head _),room.fresh dst,?_,?_,?_,sprec,token⟩
  · change s.sp+0 = _
    rw [h.sp,VarField.input,localPtr,bd];rfl
  · change s.sp+8 = _
    rw [h.sp,VarField.cap,localPtr,bd];rfl
  · change s.sp+16 = _
    rw [h.sp,VarField.out,localPtr,bd];rfl

end Quic.PacketBuild.ARM64
