import Proofs.QuicOnAckX86Which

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

def numberLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+226,3,[(.read,v,8)]⟩,
   ⟨b.entry+229,3,[]⟩]

theorem numberScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (numberLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 226)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v,8)) (.inl (data.first g)))) ?_
  refine Scoped.cons (g.observed (d := 229)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def held (v n : Address) (row : Receipt) :
    HistoryProbe.Held := ⟨row.number,v,n⟩

theorem startProbe (e : Loaded l a) (h : Walking a q k m u z v n s 226)
    (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (numberLog a.b v) s t ∧
      HistoryProbe.Cursor a q (bytes s.mem) (held v n row) t 232 0 := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.first g
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : u0.rip = a.b.entry+226 := act.pc
  have val : s.mem.readSize .q s.regs.rax = row.number := by
    erw [h.ptr,read_word _ _ fit]
    exact (h.sweep.bank.stateWord g hit).trans data.number
  have r0 := at_inst226 (s := u0) e act.frame act.live p0
  let u1 := inst226 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,3,[(.read,u0.regs.rax,8)]⟩] u0 u1 at r0
  rw [p0,h.ptr] at r0
  have p1 : u1.rip = a.b.entry+229 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst229 (s := u1) e act.frame act.live p1
  let u2 := inst229 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+232 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,rfl,val,h.ptr,h.left,rfl⟩

def seekLog (b : Buffers) (v : Address) (row : Receipt) (rs : List Range) :=
  numberLog b v ++ HistoryProbe.searchLog b row.number.toNat 0 rs

theorem seekScope (e : Loaded l a) (data : RowData a.b u v row) (ranges : Ranges a.b q u 0 rs) :
    Scoped os.profile a.b (seekLog a.b v row rs) :=
  (numberScope e data).append (HistoryProbe.searchScope e _ ranges)

theorem seek (e : Loaded l a) (h : Walking a q k m u z v n s 226)
    (data : RowData a.b u v row) (ranges : Ranges a.b q u 0 rs) :
    ∃ t, Path engine os.profile a.b (seekLog a.b v row rs) s t ∧
      Walking a q k m u z v n t (if rs.any (·.contains row.number.toNat) then 261 else 305) ∧
      t.regs.rdx = row.number := by
  obtain ⟨u1,beg,cursor⟩ := startProbe e h data
  obtain ⟨t,_,path,done⟩ := HistoryProbe.search e (ranges.installed e.geometry h.sweep.bank) cursor
  have bank : Installed os.profile a.b u (bytes t.mem) (localSlots a q k m z) := by
    rw [done.mem]
    exact h.sweep.bank
  exact ⟨t,beg.append path,⟨⟨done.active,bank⟩,done.ptr,done.progress⟩,
    done.pn⟩

end Quic.OnAck.X86_64
