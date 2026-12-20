import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86LossCount

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

def selectLossLog (b : Buffers) : List Event :=
  [⟨b.entry+916,7,[(.read,b.stream+136,8)]⟩,
   ⟨b.entry+923,7,[(.read,b.stream+144,8)]⟩,
   ⟨b.entry+930,3,[]⟩,
   ⟨b.entry+933,2,[]⟩,
   ⟨b.entry+935,2,[]⟩,
   ⟨b.entry+937,5,[]⟩]

theorem selectLossScope (e : Loaded l a) : Scoped os.profile a.b (selectLossLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 916)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+136,8)) (show reads os.profile a.b (a.b.stream+136) 8 from
        .inl (g.streamRead (i := 136) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 923)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+144,8)) (show reads os.profile a.b (a.b.stream+144) 8 from
        .inl (g.streamRead (i := 144) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 930)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 933)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 935)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 937)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem selectLoss (e : Loaded l a) (src : DataAt a s 916 q)
    (valid : ValidLoss a.b q) (pending : q.losses.count ≠ 0) :
    ∃ t m, Path engine os.profile a.b (selectLossLog a.b) s t ∧
      Selected a m q (lossJob q) .lost t ∧
      DataView os.profile a.b (bytes a.initial.mem) m q := by
  obtain ⟨first,last⟩ := LossImage.head (q := q) (src.words e).losses
  have lt := (valid.head pending).1
  obtain ⟨h,m,bank,data⟩ := src
  have start : s.mem.readSize .q (s.regs.rbp+136) = BitVec.ofNat 64 (lossJob q).offset := by
    rw [h.stream];exact wordFromNat first
  have count : s.mem.readSize .q (s.regs.rbp+144) - s.mem.readSize .q (s.regs.rbp+136) = BitVec.ofNat 64 (lossJob q).count := by
    rw [h.stream];exact wordFromNat (wordSub last first (Nat.le_of_lt lt))
  have p0 : s.rip = a.b.entry+916 := h.pc
  let u1 := inst916 s
  have r0 := at_inst916 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.rbp+136,8)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have p1 : u1.rip = a.b.entry+923 := by
    change s.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst923 u1
  have r1 := at_inst923 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,7,[(.read,s.regs.rbp+144,8)]⟩] u1 u2 at r1
  rw [p1,h.stream] at r1
  have p2 : u2.rip = a.b.entry+930 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst930 u2
  have r2 := at_inst930 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+933 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst933 u3
  have r3 := at_inst933 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,2,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+935 := by
    change u3.rip+2 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst935 u4
  have r4 := at_inst935 (s := u4) e h.frame h.live p4
  change Path engine os.profile a.b [⟨u4.rip,2,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+937 := by
    change u4.rip+2 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst937 (s := u5) e h.frame h.live p5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 (inst937 u5) at r5
  rw [p5] at r5
  have path : Path engine os.profile a.b (selectLossLog a.b) s (inst937 u5) :=
    r0.append (r1.append (r2.append (r3.append (r4.append r5))))
  have dest : u5.rip+5+221 = a.b.entry+1163 := by rw [p5];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+1163) = true :=
    (e.executable _ (e.geometry.site (d := 1163) (by rw [size os];decide))).2
  rw [inst937,dest,Cpu.setRipChecked,if_pos canon] at path
  exact ⟨_,m,path,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank,start,rfl,count,rfl⟩,data⟩

end Quic.StreamOut.X86_64
