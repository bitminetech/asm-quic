import Proofs.QuicOnAckARM64Candidate
import Proofs.QuicOnAckARM64RecordProbeLoop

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


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def sentNumberLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+396,4,[(.read,v,8)]⟩,
   ⟨b.entry+400,4,[]⟩]

theorem sentNumberScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (sentNumberLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 396)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v,8)) (.inl (data.first g)))) ?_
  refine Scoped.cons (g.observed (d := 400)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def heldRecord (v n : Address) (row : Receipt) (z : Evidence) (k : SpaceID) (b : Buffers) :
    RecordProbe.Held := ⟨row.number,v,n,row.info,z.flags,k.ptr b⟩

theorem startRecordProbe (e : Loaded l a) (h : Candidate a q k m u z v n row s 396)
    (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (sentNumberLog a.b v) s t ∧
      RecordProbe.Cursor a q (bytes s.mem) (heldRecord v n row z k a.b) t 404 0 := by
  have g := e.geometry
  have act := h.cursor.sweep.active
  have hit := data.first g
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : u0.pc = a.b.entry+396 := act.pc
  have val : s.mem.read64 (reg s 0) = row.number := by
    erw [h.ptr,read_word _ _ fit]
    exact (h.cursor.sweep.bank.stateWord g hit).trans data.number
  have r0 := at_inst396 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [h.ptr];exact .inl hit))
  let u1 := inst396 u0
  change Path engine os.profile a.b [⟨a.b.entry+396,4,[(.read,reg u0 0,8)]⟩] u0 u1 at r0
  rw [h.ptr] at r0
  have p1 : u1.pc = a.b.entry+400 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst400 (s := u1) e act.frame act.live p1
  let u2 := inst400 u1
  change Path engine os.profile a.b [⟨a.b.entry+400,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+404 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,rfl,val,h.ptr,h.cursor.index,h.info,h.cursor.sweep.batch,h.cursor.sweep.selected,rfl⟩

def seekRecordLog (b : Buffers) (v : Address) (row : Receipt) (rs : List Range) :=
  sentNumberLog b v ++ RecordProbe.searchLog b row.number.toNat 0 rs

theorem seekRecordScope (e : Loaded l a) (data : RowData a.b u v row) (ranges : Ranges a.b q u 0 rs) :
    Scoped os.profile a.b (seekRecordLog a.b v row rs) :=
  (sentNumberScope e data).append (RecordProbe.searchScope e _ ranges)

theorem seekRecord (e : Loaded l a) (h : Candidate a q k m u z v n row s 396)
    (data : RowData a.b u v row) (ranges : Ranges a.b q u 0 rs) :
    ∃ t, Path engine os.profile a.b (seekRecordLog a.b v row rs) s t ∧
      Pending a q k m u z v n row t (if rs.any (·.contains row.number.toNat) then 440 else 324) := by
  obtain ⟨u1,beg,cursor⟩ := startRecordProbe e h data
  obtain ⟨t,_,path,done⟩ := RecordProbe.search e (ranges.installed e.geometry h.cursor.sweep.bank) cursor
  have bank : Installed os.profile a.b u (bytes t.mem) (localSlots a q k m z) := by
    rw [done.mem]
    exact h.cursor.sweep.bank
  exact ⟨t,beg.append path,⟨⟨⟨done.active,bank,done.flags,done.selected⟩,done.progress⟩,
    done.ptr,done.info⟩,done.pn⟩

end Quic.OnAck.ARM64
