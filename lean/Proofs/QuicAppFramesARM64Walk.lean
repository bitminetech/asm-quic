import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64Iterate

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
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

variable {start : Nat} {base : Bytes} {j : Field} {i n : Nat}

open Quic.StreamFrame.Registered (Placed)

theorem copyEnd (_e : Loaded l a) (m : Moving a base start j s i 0) :
    ∃ t, Path engine os.profile a.b (copyLog os.profile a.b start j i 0) s t ∧
      Active a t (nextPC j) (start + (j.encoded a.b.q).length) ∧
      Placed base (bytes t.mem) (a.b.atByte start) (j.encoded a.b.q) ∧
      (j = .retire → reg t 24 = a.b.q.sequence.toBitVec) := by
  have done : i = (j.encoded a.b.q).length := m.remaining
  exact ⟨s,.nil _,by rw [← done];exact m.active,m.filled.finish done,m.retirement⟩

theorem copyField (e : Loaded l a) (m : Moving a base start j s i n) :
    ∃ t, Path engine os.profile a.b (copyLog os.profile a.b start j i n) s t ∧
      Active a t (nextPC j) (start + (j.encoded a.b.q).length) ∧
      Placed base (bytes t.mem) (a.b.atByte start) (j.encoded a.b.q) ∧
      (j = .retire → reg t 24 = a.b.q.sequence.toBitVec) := by
  induction n generalizing i s with
  | zero => exact copyEnd e m
  | succ n ih =>
    obtain ⟨u,path,step⟩ := iterateField e m
    obtain ⟨t,rest,last⟩ := ih step
    exact ⟨t,path.append rest,last⟩

end Quic.AppFrames.ARM64
