import Proofs.QuicOnAckARM64ThroughSpace
import Proofs.QuicOnAckARM64LargestSites
import Proofs.QuicOnAckMaximum

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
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


open Quic.StreamFree.Registered (wordAt subinside)
variable {m : Bytes} {q : Request} {k : SpaceID}

def compareLog (p : Profile) (b : Buffers) (k : SpaceID) : List Event :=
  [⟨b.entry+92,4,[(.read,cell p b 168,8)]⟩,
   ⟨b.entry+96,4,[]⟩,
   ⟨b.entry+100,4,[]⟩,
   ⟨b.entry+104,4,[(.read,b.ranges+8,8)]⟩,
   ⟨b.entry+108,4,[(.read,k.ptr b+16,8)]⟩]

theorem compareScope (e : Loaded l a) (k : SpaceID) (fit : 16 ≤ a.b.rangeExtent) : Scoped os.profile a.b (compareLog os.profile a.b k) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 92)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 168,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 168) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 96)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 100)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 104)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.ranges+8,8)) (.inr (.inr (.inl (g.rangeHit (d := 8) fit)))))) ?_
  refine Scoped.cons (g.observed (d := 108)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,k.ptr a.b+16,8)) (.inl (g.priorHit k)))) ?_
  exact .empty


theorem compareInputs (e : Loaded l a) (fit : 16 ≤ a.b.rangeExtent) (act : Active a q s 92)
    (bank : Installed os.profile a.b m (bytes s.mem) ((168,k.offset)::frozen a q m))
    (batch : reg s 25 = 0) :
    ∃ t, Path engine os.profile a.b (compareLog os.profile a.b k) s t ∧
      Active a q t 112 ∧ Installed os.profile a.b m (bytes t.mem) (frozen a q m) ∧
      reg t 25 = 0 ∧ reg t 26 = (k.ptr a.b) ∧
      reg t 9 = (largest a.b m) ∧ reg t 10 = (prior a.b m k) := by
  have g := e.geometry
  have loc := g.frameWord (off := 168) (w := 8) (by cases os <;> decide) (by decide)
  have fit0 := subvalid g.scratch loc
  have hit := g.rangeHit (d := 8) fit
  have fit3 := subvalid g.pairs hit
  have hit4 := g.priorHit k
  have fit4 := subvalid g.state hit4
  have val0 : s.mem.read64 (s.sp+168) = k.offset := by
    erw [act.sp,read_word _ _ fit0]
    exact bank.value _ _ List.mem_cons_self
  let u0 := s
  have p0 : u0.pc = a.b.entry+92 := act.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have r0 := at_inst92 (s := u0) e act.frame act.live p0 al (act.frame.read e _ _ (by rw [act.sp]; exact .inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) loc)))))
  let u1 := inst92 u0
  change Path engine os.profile a.b [⟨a.b.entry+92,4,[(.read,u0.sp+168,8)]⟩] u0 u1 at r0
  rw [act.sp] at r0
  have p1 : u1.pc = a.b.entry+96 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst96 (s := u1) e act.frame act.live p1
  let u2 := inst96 u1
  change Path engine os.profile a.b [⟨a.b.entry+96,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+100 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst100 (s := u2) e act.frame act.live p2
  let u3 := inst100 u2
  change Path engine os.profile a.b [⟨a.b.entry+100,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+104 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have ranges3 : reg u3 21 = a.b.ranges := act.ranges
  have val3 : u3.mem.read64 (reg u3 21+8) = largest a.b m := by
    erw [ranges3,read_word _ _ fit3]
    exact bank.largest g fit
  have r3 := at_inst104 (s := u3) e act.frame act.live p3 (act.frame.read e _ _ (by rw [ranges3];exact .inr (.inr (.inl hit))))
  let u4 := inst104 u3
  change Path engine os.profile a.b [⟨a.b.entry+104,4,[(.read,reg u3 21+8,8)]⟩] u3 u4 at r3
  rw [ranges3] at r3
  have p4 : u4.pc = a.b.entry+108 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have ptr4 : reg u4 26 = k.ptr a.b := by
    change reg s 19 + s.mem.read64 (s.sp+168) = _
    rw [act.connection,val0];rfl
  have val4 : u4.mem.read64 (reg u4 26+16) = prior a.b m k := by
    erw [ptr4,read_word _ _ fit4]
    exact bank.prior g k
  have r4 := at_inst108 (s := u4) e act.frame act.live p4 (act.frame.read e _ _ (by rw [ptr4];exact .inl hit4))
  let u5 := inst108 u4
  change Path engine os.profile a.b [⟨a.b.entry+108,4,[(.read,reg u4 26+16,8)]⟩] u4 u5 at r4
  rw [ptr4] at r4
  have p5 : u5.pc = a.b.entry+112 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  exact ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨act.frame,p5,act.sp,act.arena,act.ranges,act.space,act.count,
    act.delay,act.connection,act.live,act.vectors,act.platform⟩,bank.drop,batch,
    ptr4,val3,val4⟩

end Quic.OnAck.ARM64
