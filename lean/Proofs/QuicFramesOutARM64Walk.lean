import Proofs.QuicFramesOutARM64Iterate

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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

variable {start : Nat} {base : Bytes} {j : VarField} {i n : Nat}

open Quic.StreamFrame.Registered (Placed)

theorem copyEnd (_e : Loaded l a) (m : Moving a base start j s i 0) :
    ∃ t, Path engine os.profile a.b (copyLog os.profile a.b start j i 0) s t ∧
      Active a t (nextPC j) start ∧
      Placed base (bytes t.mem) (a.b.atByte start) (j.encoded a.b) ∧
      reg t 0 = fieldDest a.b start (j.encoded a.b).length := by
  have done : i = (j.encoded a.b).length := m.remaining
  exact ⟨s,.nil _,m.active,m.filled.finish done,by rw [← done];exact m.dest⟩

theorem copyField (e : Loaded l a) (m : Moving a base start j s i n) :
    ∃ t, Path engine os.profile a.b (copyLog os.profile a.b start j i n) s t ∧
      Active a t (nextPC j) start ∧
      Placed base (bytes t.mem) (a.b.atByte start) (j.encoded a.b) ∧
      reg t 0 = fieldDest a.b start (j.encoded a.b).length := by
  induction n generalizing i s with
  | zero => exact copyEnd e m
  | succ n ih =>
    obtain ⟨u,path,step⟩ := iterateField e m
    obtain ⟨t,rest,last⟩ := ih step
    exact ⟨t,path.append rest,last⟩

end Quic.FramesOut.ARM64
