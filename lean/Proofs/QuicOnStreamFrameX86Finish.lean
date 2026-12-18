import Proofs.QuicOnStreamFrameX86InsertBack
import Proofs.QuicOnStreamFrameX86Return

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Exiting (a : Invocation os) (s : Cpu) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 221

def jumpLog (p : Buffers) : List Event :=
  [⟨p.entry + 204, 2, []⟩]

def resetLog (p : Buffers) : List Event :=
  [⟨p.entry + 221, 2, []⟩]

def finishLog (p : Buffers) := resetLog p ++ exitLog p

theorem finish (e : Loaded load a) (k : Exiting a s) :
    ∃ t, Runs a (finishLog a.b) s t ∧ Done 0 a (bytes s.mem) t ∧
      bytes t.mem = bytes s.mem := by
  have c := k.base
  have p := c.atPC k.pc
  let u := op31c0 s
  have ep : Epilogue a (bytes s.mem) u := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp⟩
  have pc : u.rip = (buffers a).entry + 223 := by
    change s.rip + 2 = _
    rw [p.pc,BitVec.add_assoc]; rfl
  obtain ⟨t,path,d,eq⟩ := restore_exit e ep pc (code := 0) rfl
  have head : Runs a (resetLog a.b) s u := by
    have step := site56 e p
    simp only [observe,p.pc] at step
    exact step
  exact ⟨t,head.append path,d,eq⟩

theorem afterInsert (e : Loaded load a) (c : Epilogue a (bytes s.mem) s)
    (pc : s.rip = a.b.segmentResume os.profile) :
    ∃ t, Runs a (jumpLog a.b) s t ∧ Exiting a t ∧ bytes t.mem = bytes s.mem := by
  have link : s.rip = (buffers a).entry + BitVec.ofNat 64 204 := by rw [pc]; cases os <;> rfl
  have p := c.atPC link

  have target : s.rip+2+15 = a.b.entry+221 := by
    rw [p.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have step := site53 e p (by rw [target]; exact exit_pc e)
  simp only [observe,p.pc] at step
  refine ⟨opeb0f s,step,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp⟩,?_⟩,rfl⟩
  exact target

end Quic.OnStreamFrame.X86_64
