import Proofs.QuicFramesOutX86ThroughOffset
import Proofs.QuicFramesOutX86LengthSites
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


def sizeCursor (b : Buffers) (q : Quic.FramesOut.State) :=
  offsetEnd b q

def sizeSlots (a : Invocation os) (q : Quic.FramesOut.State) :=
  (32,sendWord a.b q)::cryptoSlots a q

structure BeforeLength (a : Invocation os) (s : Cpu) (q : Quic.FramesOut.State) : Prop where
  active : Active a s 840 (sizeCursor a.b q)
  arg : s.regs.rdi = (scratchAt os.profile a.b 0)
  out : s.regs.rsi = (scratchAt os.profile a.b 8)
  state : ∃ m, Installed os.profile a.b m (bytes s.mem) (sizeSlots a q) ∧
    DataView os.profile a.b (bytes a.initial.mem) m (offsetState a.b q)

def stageLengthLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+817,3,[]⟩,
   ⟨b.entry+820,5,[(.read,cell p b 120,8)]⟩,
   ⟨b.entry+825,5,[(.write,cell p b 32,8)]⟩,
   ⟨b.entry+830,5,[]⟩,
   ⟨b.entry+835,5,[]⟩]

theorem stageLengthScope (e : Loaded l a) : Scoped os.profile a.b (stageLengthLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 817)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 820)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 120,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 120) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 825)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8)) (g.cellWrite (i := 32) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 830)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 835)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem stageLength (e : Loaded l a) (ready : AfterOffset a s q) :
    ∃ t, Path engine os.profile a.b (stageLengthLog os.profile a.b) s t ∧ BeforeLength a t q := by
  have g := e.geometry
  have h := ready.active
  obtain ⟨m,bank,view⟩ := ready.state
  have hit : (120,sendWord a.b q) ∈ cryptoSlots a q := .head _
  have addr : s.regs.rsp+120 = cell os.profile a.b 120 := by rw [h.sp];rfl
  have get : s.mem.readSize .q (s.regs.rsp+120) = sendWord a.b q := by
    rw [addr,read_word _ _ (bank.cellValid g hit)]
    exact bank.value _ _ hit
  have wr0 := g.cellWrite (i := 32) (by cases os <;> decide)
  have loc0 : s.regs.rsp+32 = cell os.profile a.b 32 := by
    rw [h.sp];rfl
  have p0 : s.rip = a.b.entry+817 := h.pc
  let u1 := inst817 s
  have r0 := at_inst817 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+820 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst820 u1
  have r1 := at_inst820 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.read,s.regs.rsp+120,8)]⟩] u1 u2 at r1
  rw [p1,addr] at r1
  have p2 : u2.rip = a.b.entry+825 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst825 u2
  have r2 := at_inst825 (s := u2) e h.frame h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,s.regs.rsp+32,8)]⟩] u2 u3 at r2
  rw [p2,loc0] at r2
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := u3) (w := sendWord a.b q) wr0
    (by rw [← loc0,← get] <;> rfl)
  have bank0 := bank.push (i := 32) (w := sendWord a.b q) g
    (by cases os <;> decide) (by decide) (by simp [cryptoSlots,dataSlots,saved]) mem0
  have p3 : u3.rip = a.b.entry+830 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst830 u3
  have r3 := at_inst830 (s := u3) e fr0 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+835 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst835 u4
  have r4 := at_inst835 (s := u4) e fr0 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+840 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨fr0,p5,h.sp,h.arena,h.sprec,h.space,h.connection,ready.dst,h.limit,h.live,h.direction,h.ambient⟩,?_,?_,m,bank0,view⟩
  · change s.regs.rsp+32 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp+40 = _
    rw [h.sp];cases os <;> rfl

end Quic.FramesOut.X86_64
