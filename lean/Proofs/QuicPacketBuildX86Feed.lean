import Proofs.QuicPacketBuildX86FeedSites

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

variable {xs : List (Nat × Address)}

def feedRetryLog (pr : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+290,2,[]⟩,
   ⟨b.entry+292,2,[]⟩,
   ⟨b.entry+296,5,[(.read,localPtr pr b 32,8)]⟩,
   ⟨b.entry+301,5,[]⟩,
   ⟨b.entry+306,5,[(.read,localPtr pr b 16,8)]⟩,
   ⟨b.entry+311,3,[]⟩]

theorem feedRetryScope (e : Loaded l a) : Scoped os.profile a.b (feedRetryLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 290)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 292)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 296)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 32,8)) (show reads os.profile a.b (localPtr os.profile a.b 32) 8 from .inr (.inr (.inr (g.localInside (off := 32) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 301)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 306)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 16,8)) (show reads os.profile a.b (localPtr os.profile a.b 16) 8 from .inr (.inr (.inr (g.localInside (off := 16) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 311)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem feedRetry (e : Loaded l a)
    (res : PutResult a m a.b.cursor (putSaved os.profile (a.b.atByte n) xs) .retry s)
    (fit : a.b.start + n + (VarField.retry.encoded a.b).length ≤ 1184) :
    ∃ t, Path engine os.profile a.b (feedRetryLog os.profile a.b) s t ∧
      Moving a (bytes s.mem) n .retry t 0 (VarField.retry.encoded a.b).length := by
  have g := e.geometry
  have h := res.active
  have dst : s.mem.readSize .q (s.regs.rsp+64) = a.b.atByte n := by
    have val : wordAt (bytes s.mem) (localPtr os.profile a.b 32) = a.b.atByte n :=
      res.slots.value _ _ (.head _)
    have ptr : s.regs.rsp+64 = localPtr os.profile a.b 32 := by rw [h.sp];cases os <;> rfl
    rw [ptr]
    exact (read_word _ _ (subvalid g.stack (g.localInside (off := 32) (by decide) (by decide)))).trans val
  have len : s.mem.readSize .q (s.regs.rsp+48) = BitVec.ofNat 64 (VarField.retry.encoded a.b).length := by
    have ptr : s.regs.rsp+48 = localPtr os.profile a.b 16 := by rw [h.sp];cases os <;> rfl
    rw [ptr]
    exact (read_word _ _ (subvalid g.stack (g.localInside (off := 16) (by decide) (by decide)))).trans res.current.size
  have src : s.regs.rsp+56 = fieldSource os.profile a.b .retry 0 := by
    rw [h.sp,fieldSource,Vput.wireAddress,VarField.out,localPtr,
      show bodyStart os.profile = 32 by cases os <;> rfl,BitVec.add_assoc];rfl
  have p0 : s.rip = a.b.entry + 290 := h.pc
  let u1 := inst290 s
  have r0 := at_inst290 e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,2,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry + 292 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst292 (s := u1) e h.frame h.live p1
  have good : Cc.e.eval u1.flags = true := by
    change Cc.e.eval (Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags) = _
    rw [res.zero];rfl
  have target : u1.rip+2+2 = a.b.entry+296 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  have canon := (e.executable _ (g.site (d := 296) (by rw [size os];decide))).2
  let u2 := {u1 with rip := a.b.entry+296}
  erw [inst292,if_pos good,target,Cpu.setRipChecked,if_pos canon] at r1
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry + 296 := rfl
  let u3 := inst296 u2
  have loc32 : u2.regs.rsp+64 = localPtr os.profile a.b 32 := by
    change s.regs.rsp+64 = _
    rw [h.sp];cases os <;> rfl
  have r2 := at_inst296 (s := u2) e h.frame h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.read,u2.regs.rsp+64,8)]⟩] u2 u3 at r2
  rw [p2,loc32] at r2
  have p3 : u3.rip = a.b.entry + 301 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst301 u3
  have r3 := at_inst301 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry + 306 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst306 u4
  have loc16 : u4.regs.rsp+48 = localPtr os.profile a.b 16 := by
    change s.regs.rsp+48 = _
    rw [h.sp];cases os <;> rfl
  have r4 := at_inst306 (s := u4) e h.frame h.live p4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,5,[(.read,u4.regs.rsp+48,8)]⟩] u4 u5 at r4
  rw [p4,loc16] at r4
  have p5 : u5.rip = a.b.entry + 311 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst311 u5
  have r5 := at_inst311 (s := u5) e h.frame h.live p5
  change Path engine os.profile a.b [⟨u5.rip,3,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry + 314 := by
    change u5.rip+3 = _
    rw [p5,BitVec.add_assoc];rfl
  exact ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),
    ⟨h.frame,p6,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,
    Copying.beginCopy res.current fit,dst,Nat.zero_add _,src,len⟩

end Quic.PacketBuild.X86_64
