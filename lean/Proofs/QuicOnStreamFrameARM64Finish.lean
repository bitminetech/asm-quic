import Proofs.QuicOnStreamFrameARM64InsertBack
import Proofs.QuicOnStreamFrameARM64Return

namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Exiting (a : Invocation os) (s : State) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 208

def jumpLog (p : Buffers) : List Event :=
  [⟨p.entry + 196, 4, []⟩]

def resetLog (p : Buffers) : List Event :=
  [⟨p.entry + 208, 4, []⟩]

def finishLog (p : Buffers) := resetLog p ++ exitLog p

theorem finish (e : Loaded load a) (k : Exiting a s) :
    ∃ t, Runs a (finishLog a.b) s t ∧ Done 0 a (bytes s.mem) t ∧
      bytes t.mem = bytes s.mem := by
  have c := k.base
  have p := c.atPC k.pc
  let u := opd2800000 s
  have ep : Epilogue a (bytes s.mem) u := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩
  have pc : u.pc = (buffers a).entry + 212 := by
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]; rfl
  obtain ⟨t,path,d,eq⟩ := restore_exit e ep pc (code := 0) rfl
  have head : Runs a (resetLog a.b) s u := by
    have step := site52 e p
    simp only [observe] at step
    exact step
  exact ⟨t,head.append path,d,eq⟩

theorem afterInsert (e : Loaded load a) (c : Epilogue a (bytes s.mem) s)
    (pc : s.pc = a.b.segmentResume os.profile) :
    ∃ t, Runs a (jumpLog a.b) s t ∧ Exiting a t ∧ bytes t.mem = bytes s.mem := by
  have link : s.pc = (buffers a).entry + BitVec.ofNat 64 196 := by rw [pc]; cases os <;> rfl
  have p := c.atPC link
  have step := site49 e p
  simp only [observe] at step
  refine ⟨op14000003 s,step,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩,?_⟩,rfl⟩
  change s.pc+12 = _
  rw [p.pc,BitVec.add_assoc]; rfl

end Quic.OnStreamFrame.ARM64
