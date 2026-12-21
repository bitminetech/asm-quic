import Proofs.QuicPacketBuildToken
import Proofs.QuicPacketBuildX86TokenSites

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

open Quic.StreamFrame.Registered (ByteWrite)

def tokenTestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+316,3,[]⟩,
   ⟨b.entry+319,5,[(.write,cell p b 8,8)]⟩,
   ⟨b.entry+324,6,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+330,2,[]⟩]

theorem tokenTestScope (e : Loaded l a) : Scoped os.profile a.b (tokenTestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 316)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 319)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,8)) (g.cellWrite (i := 8) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 324)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 16,8)) (g.slotRead (i := 16) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 330)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure LengthReady (a : Invocation os) (t : Cpu) (xs : List UInt8) : Prop where
  active : Active a t 363 a.b.cursor
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes t.mem)
    ((8,a.b.atByte xs.length)::kept a) xs

structure NeedToken (a : Invocation os) (t : Cpu) : Prop where
  active : Active a t 332 a.b.cursor
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes t.mem) (tokenSlots a)
    (sizedBytes a.b (bytes a.initial.mem))
  dst : t.regs.rax = (a.b.atByte (sizedPos a.b))

theorem tokenTest (e : Loaded l a) (c : Sized a s) :
    ∃ t, Path engine os.profile a.b (tokenTestLog os.profile a.b) s t ∧
      (if retryCount a.b = 0 then LengthReady a t (initialBytes a.b (bytes a.initial.mem))
       else NeedToken a t) := by
  have h := c.active
  have g := e.geometry
  have loc : s.regs.rsp+8 = cell os.profile a.b 8 := by rw [h.sp];rfl
  have loc16 : s.regs.rsp+16 = cell os.profile a.b 16 := by rw [h.sp];rfl
  have p0 : s.rip = a.b.entry+316 := h.pc
  let u1 := inst316 s
  have r0 := at_inst316 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+319 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst319 u1
  have r1 := at_inst319 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,s.regs.rsp+8,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  obtain ⟨f,w⟩ := store_at e (s := s) h.frame (t := u2) (w := a.b.atByte (sizedPos a.b))
    (g.cellWrite (i := 8) (by cases os <;> decide)) (by rw [← loc,← c.dst];rfl)
  have after := c.placed.push g (i := 8) (by cases os <;> decide) (by decide)
    (by simp [tokenSlots,kept,dataSlots,saved]) w
  obtain ⟨v,hv,bank⟩ := after.drop.written
  have cnt : u2.mem.readSize .q (u2.regs.rsp+16) = BitVec.ofNat 64 (retryCount a.b) := by
    change u2.mem.readSize .q (s.regs.rsp+16) = _
    rw [loc16,read_word _ _ (bank.cellValid g List.mem_cons_self)]
    exact bank.value _ _ List.mem_cons_self
  have p2 : u2.rip = a.b.entry+324 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst324 u2
  have r2 := at_inst324 (s := u2) e f h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,6,[(.read,s.regs.rsp+16,8)]⟩] u2 u3 at r2
  rw [p2,loc16] at r2
  have p3 : u3.rip = a.b.entry+330 := by
    change u2.rip+6 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst330 (s := u3) e f h.live p3
  change Path engine os.profile a.b [⟨u3.rip,2,[]⟩] u3 (inst330 u3) at r3
  have flag : Cc.e.eval u3.flags = decide (BitVec.ofNat 64 (retryCount a.b) = 0) := by
    change Cc.e.eval (Flags.sub .q (u2.mem.readSize .q (u2.regs.rsp+16)) 0 u2.flags) = _
    rw [cnt,cmpEq]
  rw [inst330,flag,p3] at r3
  by_cases z : retryCount a.b = 0
  · have canon := (e.executable _ (g.site (d := 363) (by rw [size os];decide))).2
    erw [if_pos (decide_eq_true (e.fields.retryZero.mpr z)),show a.b.entry+330+2+31 =
      a.b.entry+363 by simp only [BitVec.add_assoc];rfl,Cpu.setRipChecked,if_pos canon] at r3
    simp only [if_pos z,initialEmpty z]
    refine ⟨_,r0.append (r1.append (r2.append r3)),⟨f,rfl,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,?_⟩
    rw [sizedBytes_size]
    obtain ⟨m,hm,orig⟩ := c.placed.written
    exact ⟨c.placed.fit,m,hm,orig.drop.push g (i := 8) (by cases os <;> decide) (by decide)
      (by simp [kept,dataSlots,saved]) w⟩
  · simp only [if_neg z]
    erw [if_neg (by simpa only [decide_eq_true_eq] using mt e.fields.retryZero.mp z),
      show a.b.entry+330+2 = a.b.entry+332 by rw [BitVec.add_assoc];rfl] at r3
    exact ⟨_,r0.append (r1.append (r2.append r3)),⟨f,rfl,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,after.drop,c.dst⟩

end Quic.PacketBuild.X86_64
