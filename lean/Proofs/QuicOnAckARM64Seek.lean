import Proofs.QuicOnAckARM64Which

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

def numberLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+216,4,[(.read,v,8)]⟩,
   ⟨b.entry+220,4,[]⟩]

theorem numberScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (numberLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 216)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v,8)) (.inl (data.first g)))) ?_
  refine Scoped.cons (g.observed (d := 220)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def held (v n : Address) (row : Receipt) (z : Evidence) (k : SpaceID) (b : Buffers) :
    HistoryProbe.Held := ⟨row.number,v,n,row.info,z.flags,k.ptr b⟩

theorem startProbe (e : Loaded l a) (h : Walking a q k m u z v n s 216)
    (data : RowData a.b u v row) (tag : reg s 11 = row.info) :
    ∃ t, Path engine os.profile a.b (numberLog a.b v) s t ∧
      HistoryProbe.Cursor a q (bytes s.mem) (held v n row z k a.b) t 224 0 := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.first g
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : u0.pc = a.b.entry+216 := act.pc
  have val : s.mem.read64 (reg s 9) = row.number := by
    erw [h.ptr,read_word _ _ fit]
    exact (h.sweep.bank.stateWord g hit).trans data.number
  have r0 := at_inst216 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [h.ptr];exact .inl hit))
  let u1 := inst216 u0
  change Path engine os.profile a.b [⟨a.b.entry+216,4,[(.read,reg u0 9,8)]⟩] u0 u1 at r0
  rw [h.ptr] at r0
  have p1 : u1.pc = a.b.entry+220 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst220 (s := u1) e act.frame act.live p1
  let u2 := inst220 u1
  change Path engine os.profile a.b [⟨a.b.entry+220,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+224 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,rfl,val,h.ptr,h.left,tag,h.sweep.batch,h.sweep.selected,rfl⟩

def seekLog (b : Buffers) (v : Address) (row : Receipt) (rs : List Range) :=
  numberLog b v ++ HistoryProbe.searchLog b row.number.toNat 0 rs

theorem seekScope (e : Loaded l a) (data : RowData a.b u v row) (ranges : Ranges a.b q u 0 rs) :
    Scoped os.profile a.b (seekLog a.b v row rs) :=
  (numberScope e data).append (HistoryProbe.searchScope e _ ranges)

theorem seek (e : Loaded l a) (h : Walking a q k m u z v n s 216)
    (data : RowData a.b u v row) (ranges : Ranges a.b q u 0 rs) (tag : reg s 11 = row.info) :
    ∃ t, Path engine os.profile a.b (seekLog a.b v row rs) s t ∧
      Walking a q k m u z v n t (if rs.any (·.contains row.number.toNat) then 260 else 308) ∧
      reg t 12 = row.number ∧ reg t 11 = row.info := by
  obtain ⟨u1,beg,cursor⟩ := startProbe e h data tag
  obtain ⟨t,_,path,done⟩ := HistoryProbe.search e (ranges.installed e.geometry h.sweep.bank) cursor
  have bank : Installed os.profile a.b u (bytes t.mem) (localSlots a q k m z) := by
    rw [done.mem]
    exact h.sweep.bank
  exact ⟨t,beg.append path,⟨⟨done.active,bank,done.flags,done.selected⟩,done.ptr,done.progress⟩,
    done.pn,done.info⟩

end Quic.OnAck.ARM64
