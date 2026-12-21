import Proofs.QuicOnAckX86RecordProbeGuard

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


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

namespace RecordProbe

variable {v : Held} {i : Nat} {row : Range}

def readPairLog (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry+419,3,[]⟩,
   ⟨b.entry+422,4,[]⟩,
   ⟨b.entry+426,3,[]⟩,
   ⟨b.entry+429,3,[(.read,pair b i,8)]⟩,
   ⟨b.entry+432,4,[(.read,pair b i+8,8)]⟩,
   ⟨b.entry+436,3,[]⟩]

theorem readPairScope (e : Loaded l a) (data : PairData a.b m i row) : Scoped os.profile a.b (readPairLog a.b i) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 419)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 422)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 426)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 429)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,pair a.b i,8)) (.inr (.inr (.inl (data.left g)))))) ?_
  refine Scoped.cons (g.observed (d := 432)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,pair a.b i+8,8)) (.inr (.inr (.inl (data.right g)))))) ?_
  refine Scoped.cons (g.observed (d := 436)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem readPair (e : Loaded l a) (h : Cursor a q m v s 419 i)
    (data : PairData a.b m i row) :
    ∃ t, Path engine os.profile a.b (readPairLog a.b i) s t ∧
      Cursor a q m v t 439 (i+1) ∧
      (t.regs.r10).toNat = row.smallest ∧ (t.regs.r11).toNat = row.largest := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+419 := act.pc
  have r0 := at_inst419 (s := u0) e act.frame act.live p0
  let u1 := inst419 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+422 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst422 (s := u1) e act.frame act.live p1
  let u2 := inst422 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+426 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst426 (s := u2) e act.frame act.live p2
  let u3 := inst426 u2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+429 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have loc : u3.regs.r9 = pair a.b i := by
    change (s.regs.r8 <<< 4) + s.regs.r12 = _
    rw [h.index,act.ranges,pairShift,BitVec.add_comm];rfl
  have mid : Cursor a q m v u3 429 i :=
    ⟨⟨act.frame,p3,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.mem,h.pn,h.ptr,h.info,h.index⟩
  clear_value u3
  have h := mid
  have act := h.active
  have r3 := at_inst429 (s := u3) e act.frame act.live p3
  let u4 := inst429 u3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,3,[(.read,u3.regs.r9,8)]⟩] u3 u4 at r3
  rw [p3,loc] at r3
  have p4 : u4.rip = a.b.entry+432 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have loc4 : u4.regs.r9 = pair a.b i := loc
  have r4 := at_inst432 (s := u4) e act.frame act.live p4
  let u5 := inst432 u4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,4,[(.read,u4.regs.r9+8,8)]⟩] u4 u5 at r4
  rw [p4,loc4] at r4
  have p5 : u5.rip = a.b.entry+436 := by
    change u4.rip+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst436 (s := u5) e act.frame act.live p5
  let u6 := inst436 u5
  change Path engine os.profile a.b [⟨u5.rip,3,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry+439 := by
    change u5.rip+3 = _
    rw [p5,BitVec.add_assoc];rfl
  have low : (u3.mem.readSize .q (u3.regs.r9)).toNat = row.smallest := by
    erw [loc,read_word _ _ (subvalid g.pairs (data.left g))]
    change (wordAt (bytes u3.mem) (pair a.b i)).toNat = _
    rw [h.mem,data.low]
  have high : (u3.mem.readSize .q (u3.regs.r9+8)).toNat = row.largest := by
    erw [loc,read_word _ _ (subvalid g.pairs (data.right g))]
    change (wordAt (bytes u3.mem) (pair a.b i+8)).toNat = _
    rw [h.mem,data.high]
  have idx : u6.regs.r8 = BitVec.ofNat 64 (i+1) := by
    change u3.regs.r8+1 = _
    rw [h.index,BitVec.ofNat_add];rfl
  exact ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨⟨act.frame,p6,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.mem,h.pn,h.ptr,h.info,idx⟩,low,high⟩

end RecordProbe
end Quic.OnAck.X86_64
