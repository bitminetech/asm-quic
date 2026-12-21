import Proofs.QuicPacketBuildX86CheckCount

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

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

open Quic.AppFrames.Registered (Views)
variable {xs : List UInt8} {gap : Nat} {d : FrameMap os.profile} {t : Cpu} {es : FramesLog}

open Quic.StreamFree.Registered (wordAt written)
open Quic.TPWrite.X86_64 (read_word)

def publishLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+521,4,[(.write,b.packet+16,8)]⟩,
   ⟨b.entry+525,5,[(.read,cell p b 24,8)]⟩,
   ⟨b.entry+530,4,[(.read,b.sprec+8,8),(.write,b.sprec+8,8)]⟩]

theorem publishScope (e : Loaded l a) : Scoped os.profile a.b (publishLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 521)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.packet+16,8)) (g.countWrite))) ?_
  refine Scoped.cons (g.observed (d := 525)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 24,8)) (g.slotRead (i := 24) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 530)
    (by rw [size os];decide) (by decide) (by
      intro op hop
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hop
      rcases hop with rfl|rfl
      · exact g.numberRead
      · exact numberWrite _ _)) ?_
  exact .empty

theorem publish (e : Loaded l a) (c : Pending a s) (ne : payloadSize a.b (bytes a.initial.mem) ≠ 0) :
    ∃ t, Path engine os.profile a.b (publishLog os.profile a.b) s t ∧ AtReturn a t := by
  have h := c.active
  have g := e.geometry
  have p0 : s.rip = a.b.entry+521 := h.pc
  let u1 := inst521 s
  have r0 := at_inst521 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.write,s.regs.r14+16,8)]⟩] s u1 at r0
  rw [p0,h.packet] at r0
  have value : s.regs.rax = BitVec.ofNat 64 (payloadSize a.b (bytes a.initial.mem)) := c.value
  obtain ⟨f1,store⟩ := store_at (t := u1) (w := BitVec.ofNat 64 (payloadSize a.b (bytes a.initial.mem))) e h.frame g.countWrite
    (by rw [← h.packet,← value];rfl)
  have count : bytes u1.mem = counted a.b (bytes s.mem) (payloadSize a.b (bytes a.initial.mem)) := store
  have number := c.reply.countedNumber g count
  have bank := c.reply.bank.packetStore g (g.packetWord (i := 16) (by decide)) store
  have loc : u1.regs.rsp+24 = cell os.profile a.b 24 := by
    change s.regs.rsp+24 = _
    rw [h.sp];rfl
  have p1 : u1.rip = a.b.entry+525 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst525 u1
  have r1 := at_inst525 (s := u1) e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.read,u1.regs.rsp+24,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  have ptr : u2.regs.rcx = a.b.sprec := by
    change u1.mem.readSize .q (u1.regs.rsp+24) = _
    rw [loc]
    have mem : (24,a.b.sprec) ∈ kept a := .head _
    exact (read_word _ _ (bank.cellValid g mem)).trans (bank.value _ _ mem)
  have p2 : u2.rip = a.b.entry+530 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst530 u2
  have r2 := at_inst530 (s := u2) e f1 h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,4,[(.read,u2.regs.rcx+8,8),(.write,u2.regs.rcx+8,8)]⟩] u2 u3 at r2
  rw [p2,ptr] at r2
  have p3 : u3.rip = a.b.entry+534 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have val : u2.mem.readSize .q (u2.regs.rcx+8) = a.b.number.toBitVec := by
    rw [ptr]
    exact (read_word _ _ (subvalid g.state (g.spaceRead (i := 8) (by decide)))).trans number
  obtain ⟨fr,save⟩ := store_at (s := u2) (t := u3) (w := a.b.number.toBitVec+1)
    e f1 (numberWrite os.profile a.b) (by rw [← ptr,← val];rfl)
  refine ⟨_,r0.append (r1.append (r2)),⟨fr,p3,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,c.reply.finish g ?_⟩
  rw [committed,if_neg ne,← count]
  exact save

end Quic.PacketBuild.X86_64
