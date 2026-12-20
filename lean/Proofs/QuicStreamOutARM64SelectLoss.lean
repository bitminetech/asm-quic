import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64LossCount

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

def selectLossLog (b : Buffers) : List Event :=
  [⟨b.entry+840,4,[(.read,b.stream+136,16)]⟩,
   ⟨b.entry+844,4,[]⟩,
   ⟨b.entry+848,4,[]⟩,
   ⟨b.entry+852,4,[]⟩,
   ⟨b.entry+856,4,[]⟩,
   ⟨b.entry+860,4,[]⟩]

theorem selectLossScope (e : Loaded l a) : Scoped os.profile a.b (selectLossLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 840)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+136,16)) (show reads os.profile a.b (a.b.stream+136) 16 from
        .inl (subinside g.streamRange (inside_offset g.slot (d := 136) (by change 136+16 ≤ 352;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 844)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 848)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 852)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 856)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 860)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem selectLoss (e : Loaded l a) (src : DataAt a s 840 q)
    (valid : ValidLoss a.b q) (pending : q.losses.count ≠ 0) :
    ∃ t m, Path engine os.profile a.b (selectLossLog a.b) s t ∧
      Selected a m q (lossJob q) .lost t ∧
      DataView os.profile a.b (bytes a.initial.mem) m q := by
  obtain ⟨first,last⟩ := LossImage.head (q := q) (src.words e).losses
  have lt := (valid.head pending).1
  obtain ⟨h,m,bank,data⟩ := src
  have high : reg s 20+136+8 = a.b.stream+144 := by rw [h.stream,BitVec.add_assoc];rfl
  have start : s.mem.read64 (reg s 20+136) = BitVec.ofNat 64 (lossJob q).offset := by
    rw [h.stream];exact wordFromNat first
  have count : s.mem.read64 (reg s 20+136+8) - s.mem.read64 (reg s 20+136) = BitVec.ofNat 64 (lossJob q).count := by
    rw [high,h.stream];exact wordFromNat (wordSub last first (Nat.le_of_lt lt))
  have p0 : s.pc = a.b.entry+840 := h.pc
  let u1 := inst840 s
  have r0 := at_inst840 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.stream];exact .inl (e.geometry.streamRead (i := 136) (by decide))))
    (h.frame.read e _ _ (by rw [high];exact .inl (e.geometry.streamRead (i := 144) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+840,4,[(.read,reg s 20+136,16)]⟩] s u1 at r0
  rw [h.stream] at r0
  have p1 : u1.pc = a.b.entry+844 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst844 u1
  have r1 := at_inst844 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+844,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+848 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst848 u2
  have r2 := at_inst848 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+848,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+852 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst852 u3
  have r3 := at_inst852 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+852,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+856 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst856 u4
  have r4 := at_inst856 (s := u4) e h.frame h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+856,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+860 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst860 (s := u5) e h.frame h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+860,4,[]⟩] u5 (inst860 u5) at r5
  have path : Path engine os.profile a.b (selectLossLog a.b) s (inst860 u5) :=
    r0.append (r1.append (r2.append (r3.append (r4.append r5))))
  have dest : u5.pc+216 = a.b.entry+1076 := by rw [p5];simp only [BitVec.add_assoc];rfl
  exact ⟨_,m,path,⟨⟨h.frame,dest,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,bank,start,rfl,count,rfl⟩,data⟩

end Quic.StreamOut.ARM64
