import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Iterate

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q} {j : Field} {i n : Nat}

theorem copyEnd (_e : Loaded l a) (m : Moving a fit j s i 0) :
    ∃ t, Path engine os.profile a.b (copyLog os.profile a.b fit j i 0) s t ∧
      Writing a fit t (nextPC j) (beforeField a.b.q fit j ++ j.encoded a.b.q fit) := by
  have done : i = (j.encoded a.b.q fit).length := m.remaining
  have w := m.writing
  rw [partialEnd done] at w
  exact ⟨s,.nil _,w⟩

theorem copyField (e : Loaded l a) (m : Moving a fit j s i n) :
    ∃ t, Path engine os.profile a.b (copyLog os.profile a.b fit j i n) s t ∧
      Writing a fit t (nextPC j) (beforeField a.b.q fit j ++ j.encoded a.b.q fit) := by
  induction n generalizing i s with
  | zero => exact copyEnd e m
  | succ n ih =>
    obtain ⟨u,path,step⟩ := iterateField e m
    obtain ⟨t,rest,last⟩ := ih step
    exact ⟨t,path.append rest,last⟩

end Quic.StreamFrame.ARM64
