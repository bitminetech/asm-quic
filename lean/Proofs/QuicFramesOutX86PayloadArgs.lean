import Proofs.QuicFramesOutX86PayloadSites
import Proofs.QuicFramesOutCryptoPlan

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

variable {q : Quic.FramesOut.State}


structure PayloadArgs (a : Invocation os) (s : Cpu) (q : Quic.FramesOut.State) : Prop where
  active : Active a s 887 (sizeCursor a.b q)
  dst : s.regs.rdi = (a.b.atByte (payloadStart a.b q))
  src : s.regs.rsi = (sourceAt a.b q)
  count : s.regs.rdx = (sendWord a.b q)
  state : ∃ m, Installed os.profile a.b m (bytes s.mem) (cryptoSlots a q) ∧
    DataView os.profile a.b (bytes a.initial.mem) m (headerState a.b q)

def payloadArgsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+867,7,[(.read,b.sprec+368,8)]⟩,
   ⟨b.entry+874,3,[]⟩,
   ⟨b.entry+877,5,[(.read,cell p b 112,8)]⟩,
   ⟨b.entry+882,5,[(.read,cell p b 120,8)]⟩]

theorem payloadArgsScope (e : Loaded l a) : Scoped os.profile a.b (payloadArgsLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 867)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+368,8)) (show reads os.profile a.b (a.b.sprec+368) 8 from .inl (g.spaceRead (i := 368) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 874)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 877)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 112,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 112) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 882)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 120,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 120) (by cases os <;> decide) (by decide)))))))) ?_
  exact .empty

theorem payloadArgs (e : Loaded l a) (before : BeforePayload a s q) :
    ∃ t, Path engine os.profile a.b (payloadArgsLog os.profile a.b) s t ∧ PayloadArgs a t q := by
  have h := before.active
  have g := e.geometry
  obtain ⟨m,bank,view⟩ := before.state
  have hit0 : (112,q.sent.toBitVec) ∈ cryptoSlots a q := .tail _ (.head _)
  have hit1 : (120,sendWord a.b q) ∈ cryptoSlots a q := .head _
  have data := view.cryptoWords g e.fields (fun _ fit => Quic.TPWrite.X86_64.read_word _ _ fit) bank (fun _ fit => Quic.TPWrite.X86_64.read_word _ _ fit)
  have loc0 : s.regs.rsp+112 = cell os.profile a.b 112 := by rw [h.sp];rfl
  have load0 : s.mem.readSize .q (s.regs.rsp+112) = q.sent.toBitVec := by
    rw [loc0,read_word _ _ (bank.cellValid g hit0)]
    exact bank.value _ _ hit0
  have loc1 : s.regs.rsp+120 = cell os.profile a.b 120 := by rw [h.sp];rfl
  have load1 : s.mem.readSize .q (s.regs.rsp+120) = sendWord a.b q := by
    rw [loc1,read_word _ _ (bank.cellValid g hit1)]
    exact bank.value _ _ hit1
  have p0 : s.rip = a.b.entry+867 := h.pc
  let u1 := inst867 s
  have r0 := at_inst867 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.r14+368,8)]⟩] s u1 at r0
  rw [p0,h.sprec] at r0
  have p1 : u1.rip = a.b.entry+874 := by
    change s.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst874 u1
  have r1 := at_inst874 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+877 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst877 u2
  have r2 := at_inst877 (s := u2) e h.frame h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.read,s.regs.rsp+112,8)]⟩] u2 u3 at r2
  rw [p2,loc0] at r2
  have p3 : u3.rip = a.b.entry+882 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst882 u3
  have r3 := at_inst882 (s := u3) e h.frame h.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,5,[(.read,s.regs.rsp+120,8)]⟩] u3 u4 at r3
  rw [p3,loc1] at r3
  have p4 : u4.rip = a.b.entry+887 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  refine ⟨u4,r0.append (r1.append (r2.append (r3))),⟨h.frame,p4,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,before.dst,?_,load1,m,bank,view⟩
  change s.mem.readSize .q (s.regs.r14+368)+s.regs.r15+s.mem.readSize .q (s.regs.rsp+112) = _
  rw [h.sprec,h.arena,data.offset,load0,BitVec.add_comm _ a.b.arena]
  rfl

end Quic.FramesOut.X86_64
