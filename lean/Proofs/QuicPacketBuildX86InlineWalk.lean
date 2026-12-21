import Proofs.QuicPacketBuildX86InlineBody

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

variable {q : Transfer} {j : MoveSite}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamRead (address)
variable {i : Nat} {base : Bytes}


theorem inlineEnd (e : Loaded l a) (m : Inline a q base s j.off i 0) :
    ∃ t, Path engine os.profile a.b (byteLog j a.b q i 0) s t ∧
      Active a t (j.off+2) a.b.cursor ∧
      Placed base (bytes t.mem) (q.dst a.b) (q.data base) ∧
      t.regs.rdi = (q.endAt a.b) := by
  have done : i = q.count := m.remaining
  have h := m.active
  have dst : s.regs.rdi = (q.endAt a.b) := by
    unfold Transfer.endAt
    rw [← done,← atByte_add]
    exact m.dst
  have zero : s.regs.rcx = 0 := m.count
  have path := inlineREP e j h (emptyStep _ h.live zero)
  have event : observe s moveByte = ⟨a.b.entry+BitVec.ofNat 64 j.off,2,[]⟩ := by
    simp only [moveByte,observe,zero,if_true,h.pc]
  rw [event] at path
  refine ⟨_,path,⟨h.frame,?_,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,m.filled.complete done,dst⟩
  change s.rip+2 = _
  rw [h.pc,BitVec.add_assoc,BitVec.ofNat_add];rfl

theorem inlineWalk (e : Loaded l a) (m : Inline a q base s j.off i n) :
    ∃ t, Path engine os.profile a.b (byteLog j a.b q i n) s t ∧
      Active a t (j.off+2) a.b.cursor ∧
      Placed base (bytes t.mem) (q.dst a.b) (q.data base) ∧
      t.regs.rdi = (q.endAt a.b) := by
  induction n generalizing i s with
  | zero => exact inlineEnd e m
  | succ n ih =>
    obtain ⟨u,path,step⟩ := inlineByte e m
    obtain ⟨t,rest,last⟩ := ih step
    exact ⟨t,path.append rest,last⟩

end Quic.PacketBuild.X86_64
