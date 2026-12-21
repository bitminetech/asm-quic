import Proofs.QuicOnAckX86HistoryProbeGuard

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

namespace HistoryProbe

variable {v : Held} {i : Nat} {row : Range}

def readPairLog (b : Buffers) : List Event :=
  [⟨b.entry+237,3,[]⟩,
   ⟨b.entry+240,4,[]⟩,
   ⟨b.entry+244,3,[]⟩,
   ⟨b.entry+247,3,[]⟩]

theorem readPairScope (e : Loaded l a) : Scoped os.profile a.b (readPairLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 237)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 240)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 244)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 247)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem readPair (e : Loaded l a) (h : Cursor a q m v s 237 i)
    (data : PairData a.b m i row) :
    ∃ t, Path engine os.profile a.b (readPairLog a.b) s t ∧
      Cursor a q m v t 250 (i+1) ∧
      t.regs.r9 = (pair a.b i) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+237 := act.pc
  have r0 := at_inst237 (s := u0) e act.frame act.live p0
  let u1 := inst237 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+240 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst240 (s := u1) e act.frame act.live p1
  let u2 := inst240 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+244 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst244 (s := u2) e act.frame act.live p2
  let u3 := inst244 u2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+247 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst247 (s := u3) e act.frame act.live p3
  let u4 := inst247 u3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+250 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have loc : u3.regs.r9 = pair a.b i := by
    change (s.regs.r8 <<< 4) + s.regs.r12 = _
    rw [h.index,act.ranges,pairShift,BitVec.add_comm];rfl
  have idx : u4.regs.r8 = BitVec.ofNat 64 (i+1) := by
    change s.regs.r8+1 = _
    rw [h.index,BitVec.ofNat_add];rfl
  exact ⟨u4,r0.append (r1.append (r2.append (r3))),⟨⟨act.frame,p4,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.mem,h.pn,h.ptr,h.progress,idx⟩,loc⟩

end HistoryProbe
end Quic.OnAck.X86_64
