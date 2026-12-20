import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86Iterate

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q} {j : Field} {i n : Nat}

theorem copyEnd (e : Loaded l a) (m : Moving a fit j s i 0) :
    ∃ t, Path engine os.profile a.b (copyLog os.profile a.b fit j i 0) s t ∧
      Writing a fit t (nextPC j) (beforeField a.b.q fit j ++ j.encoded a.b.q fit) := by
  have done : i = (j.encoded a.b.q fit).length := m.remaining
  have w := m.writing
  rw [partialEnd done] at w
  have h : ExitAt a s (loopPC j) := w.exitAt
  have zero : s.regs.rcx = 0 := m.count
  have path := runREP e h (emptyStep _ h.live zero)
  have event : observe s moveByte = ⟨a.b.entry + BitVec.ofNat 64 (loopPC j),2,[]⟩ := by
    simp only [moveByte,observe,zero,if_true,h.pc]
  rw [event] at path
  refine ⟨_,path,⟨h.frame,h.live,?_,h.sp,h.ambient,h.bank⟩,w.filled,w.dest,
    w.stream,w.request,w.packet,w.report,w.direction⟩
  change s.rip+2 = _
  rw [h.pc,nextPC,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem copyField (e : Loaded l a) (m : Moving a fit j s i n) :
    ∃ t, Path engine os.profile a.b (copyLog os.profile a.b fit j i n) s t ∧
      Writing a fit t (nextPC j) (beforeField a.b.q fit j ++ j.encoded a.b.q fit) := by
  induction n generalizing i s with
  | zero => exact copyEnd e m
  | succ n ih =>
    obtain ⟨u,path,step⟩ := iterateField e m
    obtain ⟨t,rest,last⟩ := ih step
    exact ⟨t,path.append rest,last⟩

end Quic.StreamFrame.X86_64
