import Proofs.QuicFramesOutX86CryptoMinSites
import Proofs.QuicFramesOutCryptoMin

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

def minBaseLog (b : Buffers) : List Event :=
  [⟨b.entry+696,4,[]⟩,
   ⟨b.entry+700,7,[(.read,b.sprec+384,8)]⟩,
   ⟨b.entry+707,7,[(.read,b.sprec+376,8)]⟩,
   ⟨b.entry+714,3,[]⟩,
   ⟨b.entry+717,3,[]⟩,
   ⟨b.entry+720,2,[]⟩]

theorem minBaseScope (e : Loaded l a) : Scoped os.profile a.b (minBaseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 696)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 700)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+384,8)) (show reads os.profile a.b (a.b.sprec+384) 8 from .inl (g.spaceRead (i := 384) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 707)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+376,8)) (show reads os.profile a.b (a.b.sprec+376) 8 from .inl (g.spaceRead (i := 376) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 714)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 717)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 720)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def minExtraLog (b : Buffers) : List Event :=
  [⟨b.entry+722,3,[]⟩]

theorem minExtraScope (e : Loaded l a) : Scoped os.profile a.b (minExtraLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 722)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


def minLog (b : Buffers) (q : Quic.FramesOut.State) := minBaseLog b ++ if takeAll b q then [] else minExtraLog b

theorem minScope (e : Loaded l a) (q : Quic.FramesOut.State) :
    Scoped os.profile a.b (minLog a.b q) := by
  unfold minLog
  apply (minBaseScope e).append
  split
  · exact .empty
  · exact minExtraScope e

theorem minLength (b : Buffers) (q : Quic.FramesOut.State) : (minLog b q).length ≤ 7 := by
  unfold minLog
  split <;> exact Nat.le_of_ble_eq_true rfl

def Chosen (b : Buffers) (t : Cpu) (q : Quic.FramesOut.State) :=
  t.regs.rcx = q.sent.toBitVec ∧ t.regs.r8 = sendWord b q

theorem selectMin (e : Loaded l a) (start : Live a s 696 q) (budget : BudgetReg a.b s q)
    (go : emitCrypto a.b q = true) :
    ∃ t, Path engine os.profile a.b (minLog a.b q) s t ∧
      Live a t 725 q ∧ Chosen a.b t q := by
  have g := e.geometry
  have h := start.1
  have data := start.cryptoData e
  have fit : a.b.start + q.app.wire.length ≤ 1184 := by
    obtain ⟨_,_,_,dv⟩ := start
    exact dv.room
  have p0 : s.rip = a.b.entry+696 := h.pc
  let u1 := inst696 s
  have r0 := at_inst696 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,4,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+700 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst700 u1
  have r1 := at_inst700 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,7,[(.read,s.regs.r14+384,8)]⟩] u1 u2 at r1
  rw [p1,h.sprec] at r1
  have p2 : u2.rip = a.b.entry+707 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst707 u2
  have r2 := at_inst707 (s := u2) e h.frame h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,7,[(.read,s.regs.r14+376,8)]⟩] u2 u3 at r2
  rw [p2,h.sprec] at r2
  have p3 : u3.rip = a.b.entry+714 := by
    change u2.rip+7 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst714 u3
  have r3 := at_inst714 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+717 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst717 u4
  have r4 := at_inst717 (s := u4) e h.frame h.live p4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+720 := by
    change u4.rip+3 = _
    rw [p4,BitVec.add_assoc];rfl
  have sent : u5.regs.rcx = q.sent.toBitVec := by
    change s.mem.readSize .q (s.regs.r14+384) = _
    rw [h.sprec,data.sent]
  have remaining : u5.regs.r8 = unsent a.b q := by
    change s.mem.readSize .q (s.regs.r14+376) - s.mem.readSize .q (s.regs.r14+384) = _
    rw [h.sprec,data.size,data.sent]
    rfl
  have room : u5.regs.rdx = payloadRoom a.b q := congrArg (fun v : Address => v - 11) budget
  have cond : Cc.be.eval u5.flags = decide (takeAll a.b q) := by
    change Cc.be.eval (Flags.sub .q u5.regs.r8 u5.regs.rdx u4.flags) = _
    rw [Quic.AckFrame.X86_64.cmpBE,remaining,room,decide_eq_decide.mpr (takeAllIff fit go)]
  have r5 := at_inst720 (s := u5) e h.frame h.live p5
  change Path engine os.profile a.b [⟨u5.rip,2,[]⟩] u5 (inst720 u5) at r5
  rw [p5] at r5
  have path : Path engine os.profile a.b (minBaseLog a.b) s (inst720 u5) :=
    r0.append (r1.append (r2.append (r3.append (r4.append r5))))
  rw [inst720,cond] at path
  unfold minLog
  by_cases pick : takeAll a.b q
  · have canon : canonical (a.b.entry+725) = true := (e.executable _ (g.site (d := 725) (by rw [size os];decide))).2
    have target : u5.rip+2+3 = a.b.entry+725 := by rw [p5];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos pick,target,Cpu.setRipChecked,if_pos canon,List.append_nil] at path ⊢
    exact ⟨_,path,start.advance rfl ⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,sent,remaining.trans (sendWordAll go pick)⟩
  · let u6 := {u5 with rip := u5.rip+2}
    have p6 : u6.rip = a.b.entry+722 := by change u5.rip+2 = _;rw [p5,BitVec.add_assoc];rfl
    have r6 := at_inst722 (s := u6) e h.frame h.live p6
    change Path engine os.profile a.b [⟨u6.rip,3,[]⟩] u6 (inst722 u6) at r6
    rw [p6] at r6
    have p7 : (inst722 u6).rip = a.b.entry+725 := by change u6.rip+3 = _;rw [p6,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg pick] at path ⊢
    exact ⟨_,path.append r6,start.advance rfl ⟨h.frame,p7,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,sent,room.trans (sendWordPart fit go pick)⟩

end Quic.FramesOut.X86_64
