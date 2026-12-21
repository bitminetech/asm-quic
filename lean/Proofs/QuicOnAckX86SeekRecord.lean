import Proofs.QuicOnAckX86Candidate
import Proofs.QuicOnAckX86RecordProbeLoop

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

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def sentNumberLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+408,3,[(.read,v,8)]⟩,
   ⟨b.entry+411,3,[]⟩]

theorem sentNumberScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (sentNumberLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 408)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v,8)) (.inl (data.first g)))) ?_
  refine Scoped.cons (g.observed (d := 411)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def heldRecord (v : Address) (row : Receipt) :
    RecordProbe.Held := ⟨row.number,v,row.info⟩

theorem startRecordProbe (e : Loaded l a) (h : Candidate a q k m u z v n row s 408)
    (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (sentNumberLog a.b v) s t ∧
      RecordProbe.Cursor a q (bytes s.mem) (heldRecord v row) t 414 0 := by
  have g := e.geometry
  have act := h.cursor.sweep.active
  have hit := data.first g
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : u0.rip = a.b.entry+408 := act.pc
  have val : s.mem.readSize .q s.regs.rax = row.number := by
    erw [h.ptr,read_word _ _ fit]
    exact (h.cursor.sweep.bank.stateWord g hit).trans data.number
  have r0 := at_inst408 (s := u0) e act.frame act.live p0
  let u1 := inst408 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,3,[(.read,u0.regs.rax,8)]⟩] u0 u1 at r0
  rw [p0,h.ptr] at r0
  have p1 : u1.rip = a.b.entry+411 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst411 (s := u1) e act.frame act.live p1
  let u2 := inst411 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+414 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,rfl,val,h.ptr,h.info,rfl⟩

def seekRecordLog (b : Buffers) (v : Address) (row : Receipt) (rs : List Range) :=
  sentNumberLog b v ++ RecordProbe.searchLog b row.number.toNat 0 rs

theorem seekRecordScope (e : Loaded l a) (data : RowData a.b u v row) (ranges : Ranges a.b q u 0 rs) :
    Scoped os.profile a.b (seekRecordLog a.b v row rs) :=
  (sentNumberScope e data).append (RecordProbe.searchScope e _ ranges)

theorem seekRecord (e : Loaded l a) (h : Candidate a q k m u z v n row s 408)
    (data : RowData a.b u v row) (ranges : Ranges a.b q u 0 rs) :
    ∃ t, Path engine os.profile a.b (seekRecordLog a.b v row rs) s t ∧
      Pending a q k m u z v n row t (if rs.any (·.contains row.number.toNat) then 449 else 323) := by
  obtain ⟨u1,beg,cursor⟩ := startRecordProbe e h data
  obtain ⟨t,_,path,done⟩ := RecordProbe.search e (ranges.installed e.geometry h.cursor.sweep.bank) cursor
  have bank : Installed os.profile a.b u (bytes t.mem) (localSlots a q k m z) := by
    rw [done.mem]
    exact h.cursor.sweep.bank
  have keep : wordAt (bytes t.mem) (cell os.profile a.b 8) = n := by
    rw [done.mem];exact h.cursor.index
  exact ⟨t,beg.append path,⟨⟨⟨done.active,bank⟩,keep⟩,
    done.ptr,done.info⟩,done.pn⟩

end Quic.OnAck.X86_64
