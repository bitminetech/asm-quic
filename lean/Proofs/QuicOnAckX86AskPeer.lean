import Proofs.QuicOnAckX86ResetTests
import Proofs.QuicOnAckX86ThroughSpace

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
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

open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat} {slots : List (Nat × Address)} {t : Cpu}

variable {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence}

theorem Sweep.savedBank (h : Sweep a q k m u z s i) :
    Installed os.profile a.b u (bytes s.mem) (saved a.initial) := by
  apply h.bank.select
  intro pair mem
  unfold localSlots
  split <;> simp [stageSlots,mem]

def askPeerLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+860,5,[]⟩,
   ⟨b.entry+865,5,[(.write,cell p b 96,8)]⟩,
   ⟨b.entry+870,5,[]⟩,
   ⟨b.entry+875,5,[]⟩]

theorem askPeerScope (e : Loaded l a) : Scoped os.profile a.b (askPeerLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 860)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 865)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 96,8)) (.inr (g.frameWord (off := 96) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 870)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 875)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem askPeer (e : Loaded l a) (h : Sweep a q k m u z s 860) :
    ∃ t, Path engine os.profile a.b (askPeerLog os.profile a.b) s t ∧
      Active a q t 880 ∧
      Installed os.profile a.b u (bytes t.mem) ((96,1)::saved a.initial) ∧
      t.regs.rdi = (spaceIn os.profile a.b) ∧ t.regs.rsi = (spaceOut os.profile a.b) := by
  have g := e.geometry
  have act := h.active
  let u3 := s
  have p3 : u3.rip = a.b.entry+860 := act.pc
  have r3 := at_inst860 (s := u3) e act.frame act.live p3
  let u4 := inst860 u3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+865 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  have sp4 : u4.regs.rsp = a.b.fp os.profile := act.sp
  have wr4 : writes os.profile a.b (cell os.profile a.b 96) 8 := .inr (g.frameWord (off := 96) (by cases os <;> decide) (by decide))
  have val4 : u4.regs.rsi = 1 := by
    rfl
  have r4 := at_inst865 (s := u4) e act.frame act.live p4
  let u5 := inst865 u4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,5,[(.write,u4.regs.rsp+96,8)]⟩] u4 u5 at r4
  rw [p4,sp4] at r4
  have p5 : u5.rip = a.b.entry+870 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  obtain ⟨f5,mem5⟩ := store_at e act.frame (s := u4) (t := u5) (w := 1) wr4 (by
    change u4.mem.writeSize .q (u4.regs.rsp+96) (u4.regs.rsi) = _
    rw [sp4,val4];rfl)
  have b5 := h.savedBank.push (i := 96) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [saved]) mem5
  have r5 := at_inst870 (s := u5) e f5 act.live p5
  let u6 := inst870 u5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry+875 := by
    change u5.rip+5 = _
    rw [p5,BitVec.add_assoc];rfl
  have r6 := at_inst875 (s := u6) e f5 act.live p6
  let u7 := inst875 u6
  change Path engine os.profile a.b [⟨u6.rip,5,[]⟩] u6 u7 at r6
  rw [p6] at r6
  have p7 : u7.rip = a.b.entry+880 := by
    change u6.rip+5 = _
    rw [p6,BitVec.add_assoc];rfl
  refine ⟨u7,r3.append (r4.append (r5.append r6)),⟨f5,p7,act.sp,act.arena,act.ranges,act.space,act.count,
    act.connection,act.live,act.direction,act.ambient⟩,b5,?_,?_⟩
  · change s.regs.rsp+96 = _
    rw [act.sp];cases os <;> rfl
  · change s.regs.rsp+104 = _
    rw [act.sp];cases os <;> rfl

end Quic.OnAck.X86_64
