import Proofs.QuicDerTimeARM64Round

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def loopLog (b : Buffers) (x : Input) (n : Nat) (os : OS) : List Observation :=
  roundLog b x n 0 os ++
  roundLog b x n 1 os ++
  roundLog b x n 2 os ++
  roundLog b x n 3 os ++
  roundLog b x n 4 os ++
  roundLog b x n 5 os

theorem loopBound (b : Buffers) (x : Input) (n : Nat) (os : OS)
    (sh : Shape x n) : cost (loopLog b x n os) ≤ 432 := by
  simp only [loopLog,cost_append]
  have h0 := roundBound b x n 0 os sh (by decide)
  have h1 := roundBound b x n 1 os sh (by decide)
  have h2 := roundBound b x n 2 os sh (by decide)
  have h3 := roundBound b x n 3 os sh (by decide)
  have h4 := roundBound b x n 4 os sh (by decide)
  have h5 := roundBound b x n 5 os sh (by decide)
  omega

theorem readFields {n : Nat} (e : Loaded load a) (sh : Shape a.input n)
    (it : Iteration a s n 0 116) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (loopLog a.b a.input n os) s t ∧
      Iteration a t n 6 196 := by
  obtain ⟨u0,r0,c0⟩ := round (i := 0) e sh (by decide) it
  obtain ⟨u1,r1,c1⟩ := round (i := 1) e sh (by decide) c0
  obtain ⟨u2,r2,c2⟩ := round (i := 2) e sh (by decide) c1
  obtain ⟨u3,r3,c3⟩ := round (i := 3) e sh (by decide) c2
  obtain ⟨u4,r4,c4⟩ := round (i := 4) e sh (by decide) c3
  obtain ⟨u5,r5,c5⟩ := round (i := 5) e sh (by decide) c4
  exact ⟨u5,((((r0.append r1).append r2).append r3).append r4).append r5,c5⟩

theorem parsedReference {n : Nat} (sh : Shape a.input n) (it : Iteration a s n 6 196) :
    reference a.input =
      assembled n (fun j => if j < 6 then wordAt (bytes s.mem) (a.b.field os.profile j)
        else 0) := by
  rw [assembled_eq sh]
  unfold assembled
  simp only [if_pos (by decide : 0 < 6),if_pos (by decide : 1 < 6),if_pos (by decide : 2 < 6),
    if_pos (by decide : 3 < 6),if_pos (by decide : 4 < 6),if_pos (by decide : 5 < 6),
    it.parsed 0 (by decide),it.parsed 1 (by decide),it.parsed 2 (by decide),
    it.parsed 3 (by decide),it.parsed 4 (by decide),it.parsed 5 (by decide)]

end Quic.DerTime.ARM64
