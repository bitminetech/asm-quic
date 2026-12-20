import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutX86GateImage
import Proofs.QuicStreamOutX86Iterate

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

variable {start : Nat} {base : Bytes} {j : Field} {i n : Nat}

open Quic.StreamFrame.Registered (Placed)

theorem copyEnd (e : Loaded l a) (m : Moving a base start j s i 0) :
    ∃ t, Path engine os.profile a.b (copyLog os.profile a.b start j i 0) s t ∧
      Active a t (nextPC j) start ∧
      Placed base (bytes t.mem) (a.b.atByte start) (j.encoded a.b.q) ∧
      t.regs.rdi = a.b.atByte (start + (j.encoded a.b.q).length) := by
  have done : i = (j.encoded a.b.q).length := m.remaining
  have h : Active a s (loopPC j) start := m.active
  have zero : s.regs.rcx = 0 := m.count
  have path := runREP e h (emptyStep _ h.live zero)
  have event : observe s moveByte = ⟨a.b.entry + BitVec.ofNat 64 (loopPC j),2,[]⟩ := by
    simp only [moveByte,observe,zero,if_true,h.pc]
  rw [event] at path
  have endAt : s.regs.rdi = a.b.atByte (start + (j.encoded a.b.q).length) := by
    rw [← done]; exact m.dest
  refine ⟨_,path,⟨h.frame,?_,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,m.filled.finish done,endAt⟩
  change s.rip+2 = _
  rw [h.pc,nextPC,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem copyField (e : Loaded l a) (m : Moving a base start j s i n) :
    ∃ t, Path engine os.profile a.b (copyLog os.profile a.b start j i n) s t ∧
      Active a t (nextPC j) start ∧
      Placed base (bytes t.mem) (a.b.atByte start) (j.encoded a.b.q) ∧
      t.regs.rdi = a.b.atByte (start + (j.encoded a.b.q).length) := by
  induction n generalizing i s with
  | zero => exact copyEnd e m
  | succ n ih =>
    obtain ⟨u,path,step⟩ := iterateField e m
    obtain ⟨t,rest,last⟩ := ih step
    exact ⟨t,path.append rest,last⟩

end Quic.StreamOut.X86_64
