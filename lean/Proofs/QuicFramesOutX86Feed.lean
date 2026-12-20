import Proofs.QuicFramesOutX86FeedSites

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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {xs : List (Nat × Address)}

def feedErrorLog (pr : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+403,2,[]⟩,
   ⟨b.entry+405,2,[]⟩,
   ⟨b.entry+409,5,[(.read,localPtr pr b 32,8)]⟩,
   ⟨b.entry+414,5,[]⟩,
   ⟨b.entry+419,5,[(.read,localPtr pr b 16,8)]⟩,
   ⟨b.entry+424,3,[]⟩]

theorem feedErrorScope (e : Loaded l a) : Scoped os.profile a.b (feedErrorLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 403)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 405)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 409)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 32,8)) (show reads os.profile a.b (localPtr os.profile a.b 32) 8 from .inr (.inr (.inr (g.localInside (off := 32) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 414)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 419)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 16,8)) (show reads os.profile a.b (localPtr os.profile a.b 16) 8 from .inr (.inr (.inr (g.localInside (off := 16) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 424)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem feedError (e : Loaded l a)
    (res : PutResult a m 0 (putSaved os.profile (a.b.atByte n) xs) .error s)
    (fit : a.b.start + n + (VarField.error.encoded a.b).length ≤ 1184) :
    ∃ t, Path engine os.profile a.b (feedErrorLog os.profile a.b) s t ∧
      Moving a (bytes s.mem) n .error t 0 (VarField.error.encoded a.b).length := by
  have g := e.geometry
  have h := res.active
  have dst : s.mem.readSize .q (s.regs.rsp+96) = a.b.atByte n := by
    have val : wordAt (bytes s.mem) (localPtr os.profile a.b 32) = a.b.atByte n :=
      res.slots.value _ _ (.head _)
    have ptr : s.regs.rsp+96 = localPtr os.profile a.b 32 := by rw [h.sp];cases os <;> rfl
    rw [ptr]
    exact (read_word _ _ (subvalid g.stack (g.localInside (off := 32) (by decide) (by decide)))).trans val
  have len : s.mem.readSize .q (s.regs.rsp+80) = BitVec.ofNat 64 (VarField.error.encoded a.b).length := by
    have ptr : s.regs.rsp+80 = localPtr os.profile a.b 16 := by rw [h.sp];cases os <;> rfl
    rw [ptr]
    exact (read_word _ _ (subvalid g.stack (g.localInside (off := 16) (by decide) (by decide)))).trans res.current.size
  have src : s.regs.rsp+88 = fieldSource os.profile a.b .error 0 := by
    rw [h.sp,fieldSource,Vput.wireAddress,VarField.out,localPtr,
      show bodyStart os.profile = 64 by cases os <;> rfl,BitVec.add_assoc];rfl
  have p0 : s.rip = a.b.entry + 403 := h.pc
  let u1 := inst403 s
  have r0 := at_inst403 e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,2,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry + 405 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst405 (s := u1) e h.frame h.live p1
  have good : Cc.e.eval u1.flags = true := by
    change Cc.e.eval (Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags) = _
    rw [res.zero];rfl
  have target : u1.rip+2+2 = a.b.entry+409 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon := (e.executable _ (g.site (d := 409) (by rw [size os];decide))).2
  let u2 := {u1 with rip := a.b.entry+409}
  erw [inst405,if_pos good,target,Cpu.setRipChecked,if_pos canon] at r1
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry + 409 := rfl
  let u3 := inst409 u2
  have loc32 : u2.regs.rsp+96 = localPtr os.profile a.b 32 := by
    change s.regs.rsp+96 = _
    rw [h.sp];cases os <;> rfl
  have r2 := at_inst409 (s := u2) e h.frame h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.read,u2.regs.rsp+96,8)]⟩] u2 u3 at r2
  rw [p2,loc32] at r2
  have p3 : u3.rip = a.b.entry + 414 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst414 u3
  have r3 := at_inst414 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry + 419 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst419 u4
  have loc16 : u4.regs.rsp+80 = localPtr os.profile a.b 16 := by
    change s.regs.rsp+80 = _
    rw [h.sp];cases os <;> rfl
  have r4 := at_inst419 (s := u4) e h.frame h.live p4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,5,[(.read,u4.regs.rsp+80,8)]⟩] u4 u5 at r4
  rw [p4,loc16] at r4
  have p5 : u5.rip = a.b.entry + 424 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst424 u5
  have r5 := at_inst424 (s := u5) e h.frame h.live p5
  change Path engine os.profile a.b [⟨u5.rip,3,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry + 427 := by
    change u5.rip+3 = _
    rw [p5,BitVec.add_assoc];rfl
  exact ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),
    ⟨h.frame,p6,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
    Copying.beginCopy res.current fit,dst,Nat.zero_add _,src,len⟩

def feedOffsetLog (pr : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+788,2,[]⟩,
   ⟨b.entry+790,2,[]⟩,
   ⟨b.entry+794,5,[(.read,localPtr pr b 32,8)]⟩,
   ⟨b.entry+799,5,[]⟩,
   ⟨b.entry+804,5,[(.read,localPtr pr b 16,8)]⟩,
   ⟨b.entry+809,3,[]⟩]

theorem feedOffsetScope (e : Loaded l a) : Scoped os.profile a.b (feedOffsetLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 788)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 790)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 794)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 32,8)) (show reads os.profile a.b (localPtr os.profile a.b 32) 8 from .inr (.inr (.inr (g.localInside (off := 32) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 799)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 804)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 16,8)) (show reads os.profile a.b (localPtr os.profile a.b 16) 8 from .inr (.inr (.inr (g.localInside (off := 16) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 809)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem feedOffset (e : Loaded l a)
    (res : PutResult a m n (putSaved os.profile (a.b.atByte n) xs) .offset s)
    (fit : a.b.start + n + (VarField.offset.encoded a.b).length ≤ 1184) :
    ∃ t, Path engine os.profile a.b (feedOffsetLog os.profile a.b) s t ∧
      Moving a (bytes s.mem) n .offset t 0 (VarField.offset.encoded a.b).length := by
  have g := e.geometry
  have h := res.active
  have dst : s.mem.readSize .q (s.regs.rsp+96) = a.b.atByte n := by
    have val : wordAt (bytes s.mem) (localPtr os.profile a.b 32) = a.b.atByte n :=
      res.slots.value _ _ (.head _)
    have ptr : s.regs.rsp+96 = localPtr os.profile a.b 32 := by rw [h.sp];cases os <;> rfl
    rw [ptr]
    exact (read_word _ _ (subvalid g.stack (g.localInside (off := 32) (by decide) (by decide)))).trans val
  have len : s.mem.readSize .q (s.regs.rsp+80) = BitVec.ofNat 64 (VarField.offset.encoded a.b).length := by
    have ptr : s.regs.rsp+80 = localPtr os.profile a.b 16 := by rw [h.sp];cases os <;> rfl
    rw [ptr]
    exact (read_word _ _ (subvalid g.stack (g.localInside (off := 16) (by decide) (by decide)))).trans res.current.size
  have src : s.regs.rsp+88 = fieldSource os.profile a.b .offset 0 := by
    rw [h.sp,fieldSource,Vput.wireAddress,VarField.out,localPtr,
      show bodyStart os.profile = 64 by cases os <;> rfl,BitVec.add_assoc];rfl
  have p0 : s.rip = a.b.entry + 788 := h.pc
  let u1 := inst788 s
  have r0 := at_inst788 e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,2,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry + 790 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst790 (s := u1) e h.frame h.live p1
  have good : Cc.e.eval u1.flags = true := by
    change Cc.e.eval (Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags) = _
    rw [res.zero];rfl
  have target : u1.rip+2+2 = a.b.entry+794 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon := (e.executable _ (g.site (d := 794) (by rw [size os];decide))).2
  let u2 := {u1 with rip := a.b.entry+794}
  erw [inst790,if_pos good,target,Cpu.setRipChecked,if_pos canon] at r1
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry + 794 := rfl
  let u3 := inst794 u2
  have loc32 : u2.regs.rsp+96 = localPtr os.profile a.b 32 := by
    change s.regs.rsp+96 = _
    rw [h.sp];cases os <;> rfl
  have r2 := at_inst794 (s := u2) e h.frame h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.read,u2.regs.rsp+96,8)]⟩] u2 u3 at r2
  rw [p2,loc32] at r2
  have p3 : u3.rip = a.b.entry + 799 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst799 u3
  have r3 := at_inst799 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry + 804 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst804 u4
  have loc16 : u4.regs.rsp+80 = localPtr os.profile a.b 16 := by
    change s.regs.rsp+80 = _
    rw [h.sp];cases os <;> rfl
  have r4 := at_inst804 (s := u4) e h.frame h.live p4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,5,[(.read,u4.regs.rsp+80,8)]⟩] u4 u5 at r4
  rw [p4,loc16] at r4
  have p5 : u5.rip = a.b.entry + 809 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst809 u5
  have r5 := at_inst809 (s := u5) e h.frame h.live p5
  change Path engine os.profile a.b [⟨u5.rip,3,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry + 812 := by
    change u5.rip+3 = _
    rw [p5,BitVec.add_assoc];rfl
  exact ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),
    ⟨h.frame,p6,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
    Copying.beginCopy res.current fit,dst,Nat.zero_add _,src,len⟩

end Quic.FramesOut.X86_64
