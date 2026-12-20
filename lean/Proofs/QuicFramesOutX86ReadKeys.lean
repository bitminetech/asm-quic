import Proofs.QuicFramesOutX86KeySites

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat} {flags : Address}

theorem readSpaceCell (e : Loaded l a) : reads os.profile a.b (cell os.profile a.b 136) 8 :=
  .inr (.inr (.inr (subinside (Geometry.scratchStack _ _)
    (e.geometry.frameWord (off := 136) (by cases os <;> decide) (by decide)))))

def appKeyLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+501,8,[(.read,cell p b 136,8)]⟩,
   ⟨b.entry+509,4,[]⟩,
   ⟨b.entry+513,7,[(.read,b.connection+1336,8)]⟩]

theorem appKeyScope (e : Loaded l a) : Scoped os.profile a.b (appKeyLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 501)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 136,8)) (readSpaceCell e))) ?_
  refine Scoped.cons (g.observed (d := 509)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 513)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+1336,8)) (show reads os.profile a.b (a.b.connection+1336) 8 from .inl (g.connectionRead (i := 1336) (by decide))))) ?_
  exact .empty

theorem appKey (e : Loaded l a) (h : Active a s 501 n)
    (index : s.mem.readSize .q (cell os.profile a.b 136) = 1336)
    (data : s.mem.readSize .q (a.b.connection+1336) = flags) :
    ∃ t, Path engine os.profile a.b (appKeyLog os.profile a.b) s t ∧ t.mem = s.mem ∧
      Active a t 520 n ∧ Cc.ne.eval t.flags = decide (flags &&& 2 ≠ 0) := by
  have p0 : s.rip = a.b.entry+501 := h.pc
  let u := inst501 s
  let v := inst509 u
  let t := inst513 v
  have loc : s.regs.rsp+136 = cell os.profile a.b 136 := by rw [h.sp];rfl
  have p1 : u.rip = a.b.entry+509 := by
    change s.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  have p2 : v.rip = a.b.entry+513 := by
    change u.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have p3 : t.rip = a.b.entry+520 := by
    change v.rip+7 = _
    rw [p2,BitVec.add_assoc];rfl
  have addr : v.regs.rax = a.b.connection+1336 := by
    change s.regs.rbx+s.mem.readSize .q (s.regs.rsp+136) = _
    rw [h.connection,loc,index]
  have r0 := at_inst501 e h.frame h.live p0
  have r1 := at_inst509 (s := u) e h.frame h.live p1
  have r2 := at_inst513 (s := v) e h.frame h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0 r2
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rsp+136,8)]⟩] s u at r0
  change Path engine os.profile a.b [⟨u.rip,4,[]⟩] u v at r1
  change Path engine os.profile a.b [⟨v.rip,7,[(.read,v.regs.rax,8)]⟩] v t at r2
  rw [p0,loc] at r0
  rw [p1] at r1
  rw [p2,addr] at r2
  refine ⟨t,r0.append (r1.append r2),rfl,
    ⟨h.frame,p3,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,?_⟩
  change Cc.ne.eval (Flags.logic .q (s.mem.readSize .q v.regs.rax &&& 2) v.undefBit.1 v.flags) = _
  rw [logicNonzero,addr,data]

def hsKeyLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+566,8,[(.read,cell p b 136,8)]⟩,
   ⟨b.entry+574,4,[]⟩,
   ⟨b.entry+578,3,[(.read,b.connection+840,8)]⟩]

theorem hsKeyScope (e : Loaded l a) : Scoped os.profile a.b (hsKeyLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 566)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 136,8)) (readSpaceCell e))) ?_
  refine Scoped.cons (g.observed (d := 574)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 578)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+840,8)) (show reads os.profile a.b (a.b.connection+840) 8 from .inl (g.connectionRead (i := 840) (by decide))))) ?_
  exact .empty

theorem hsKey (e : Loaded l a) (h : Active a s 566 n)
    (index : s.mem.readSize .q (cell os.profile a.b 136) = 840)
    (data : s.mem.readSize .q (a.b.connection+840) = flags) :
    ∃ t, Path engine os.profile a.b (hsKeyLog os.profile a.b) s t ∧ t.mem = s.mem ∧
      Active a t 581 n ∧ t.regs.rcx = flags := by
  have p0 : s.rip = a.b.entry+566 := h.pc
  let u := inst566 s
  let v := inst574 u
  let t := inst578 v
  have loc : s.regs.rsp+136 = cell os.profile a.b 136 := by rw [h.sp];rfl
  have p1 : u.rip = a.b.entry+574 := by
    change s.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  have p2 : v.rip = a.b.entry+578 := by
    change u.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have p3 : t.rip = a.b.entry+581 := by
    change v.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have addr : v.regs.rax = a.b.connection+840 := by
    change s.regs.rbx+s.mem.readSize .q (s.regs.rsp+136) = _
    rw [h.connection,loc,index]
  have r0 := at_inst566 e h.frame h.live p0
  have r1 := at_inst574 (s := u) e h.frame h.live p1
  have r2 := at_inst578 (s := v) e h.frame h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0 r2
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rsp+136,8)]⟩] s u at r0
  change Path engine os.profile a.b [⟨u.rip,4,[]⟩] u v at r1
  change Path engine os.profile a.b [⟨v.rip,3,[(.read,v.regs.rax,8)]⟩] v t at r2
  rw [p0,loc] at r0
  rw [p1] at r1
  rw [p2,addr] at r2
  refine ⟨t,r0.append (r1.append r2),rfl,
    ⟨h.frame,p3,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,?_⟩
  change s.mem.readSize .q (v.regs.rax) = _
  rw [addr,data]

end Quic.FramesOut.X86_64
