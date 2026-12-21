import Proofs.QuicOnAckX86ThroughSpace
import Proofs.QuicOnAckX86LargestSites
import Proofs.QuicOnAckMaximum

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt subinside)
variable {m : Bytes} {q : Request} {k : SpaceID}

def compareLog (p : Profile) (b : Buffers) (k : SpaceID) : List Event :=
  [⟨b.entry+97,5,[(.read,cell p b 104,8)]⟩,
   ⟨b.entry+102,4,[]⟩,
   ⟨b.entry+106,5,[(.write,cell p b 24,8)]⟩,
   ⟨b.entry+111,5,[(.read,b.ranges+8,8)]⟩,
   ⟨b.entry+116,4,[(.read,k.ptr b+16,8)]⟩]

theorem compareScope (e : Loaded l a) (k : SpaceID) (fit : 16 ≤ a.b.rangeExtent) : Scoped os.profile a.b (compareLog os.profile a.b k) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 97)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 104,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 104) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 102)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 106)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 24,8)) (.inr (g.frameWord (off := 24) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 111)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.ranges+8,8)) (.inr (.inr (.inl (g.rangeHit (d := 8) fit)))))) ?_
  refine Scoped.cons (g.observed (d := 116)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,k.ptr a.b+16,8)) (.inl (g.priorHit k)))) ?_
  exact .empty


theorem compareInputs (e : Loaded l a) (fit : 16 ≤ a.b.rangeExtent) (act : Active a q s 97)
    (bank : Installed os.profile a.b m (bytes s.mem) ((104,k.offset)::frozen a q m)) :
    ∃ t, Path engine os.profile a.b (compareLog os.profile a.b k) s t ∧
      Active a q t 120 ∧ Installed os.profile a.b m (bytes t.mem) ((24,k.ptr a.b)::frozen a q m) ∧
      t.regs.rax = (k.ptr a.b) ∧
      t.regs.rcx = (largest a.b m) ∧ t.regs.rdx = (prior a.b m k) := by
  have g := e.geometry
  have loc := g.frameWord (off := 104) (w := 8) (by cases os <;> decide) (by decide)
  have fit0 := subvalid g.scratch loc
  have hit := g.rangeHit (d := 8) fit
  have fit3 := subvalid g.pairs hit
  have hit4 := g.priorHit k
  have fit4 := subvalid g.state hit4
  have val0 : s.mem.readSize .q (s.regs.rsp+104) = k.offset := by
    erw [act.sp,read_word _ _ fit0]
    exact bank.value _ _ List.mem_cons_self
  let u0 := s
  have p0 : u0.rip = a.b.entry+97 := act.pc
  have r0 := at_inst97 (s := u0) e act.frame act.live p0
  let u1 := inst97 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rsp+104,8)]⟩] u0 u1 at r0
  rw [p0,act.sp] at r0
  have p1 : u1.rip = a.b.entry+102 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst102 (s := u1) e act.frame act.live p1
  let u2 := inst102 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+106 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have sp2 : u2.regs.rsp = a.b.fp os.profile := act.sp
  have r2 := at_inst106 (s := u2) e act.frame act.live p2
  let u3 := inst106 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,u2.regs.rsp+24,8)]⟩] u2 u3 at r2
  rw [p2,sp2] at r2
  have p3 : u3.rip = a.b.entry+111 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have loc2 : u2.regs.rax = k.ptr a.b := by
    change s.regs.rbx + s.mem.readSize .q (s.regs.rsp+104) = _
    rw [act.connection,val0];rfl
  have wr : writes os.profile a.b (cell os.profile a.b 24) 8 :=
    .inr (g.frameWord (off := 24) (by cases os <;> decide) (by decide))
  obtain ⟨f3,mem3⟩ := store_at e act.frame (s := u2) (t := u3) (w := k.ptr a.b) wr (by
    change u2.mem.writeSize .q (u2.regs.rsp+24) u2.regs.rax = _
    rw [sp2,loc2];rfl)
  have b3 := bank.drop.push (i := 24) (w := k.ptr a.b) g
    (by cases os <;> decide) (by decide) (by simp [frozen,saved]) mem3
  have ranges3 : u3.regs.r12 = a.b.ranges := act.ranges
  have val3 : u3.mem.readSize .q (u3.regs.r12+8) = largest a.b m := by
    erw [ranges3,read_word _ _ fit3]
    exact b3.largest g fit
  have r3 := at_inst111 (s := u3) e f3 act.live p3
  let u4 := inst111 u3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,5,[(.read,u3.regs.r12+8,8)]⟩] u3 u4 at r3
  rw [p3,ranges3] at r3
  have p4 : u4.rip = a.b.entry+116 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  have ptr4 : u4.regs.rax = k.ptr a.b := loc2
  have val4 : u4.mem.readSize .q (u4.regs.rax+16) = prior a.b m k := by
    erw [ptr4,read_word _ _ fit4]
    exact b3.prior g k
  have r4 := at_inst116 (s := u4) e f3 act.live p4
  let u5 := inst116 u4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,4,[(.read,u4.regs.rax+16,8)]⟩] u4 u5 at r4
  rw [p4,ptr4] at r4
  have p5 : u5.rip = a.b.entry+120 := by
    change u4.rip+4 = _
    rw [p4,BitVec.add_assoc];rfl
  exact ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨f3,p5,act.sp,act.arena,act.ranges,act.space,act.count,
    act.connection,act.live,act.direction,act.ambient⟩,b3,
    ptr4,val3,val4⟩

end Quic.OnAck.X86_64
