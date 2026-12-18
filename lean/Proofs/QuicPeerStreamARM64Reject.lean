import Proofs.QuicPeerStreamARM64Finish

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def badStateLog (p : Buffers) : List Event :=
  [⟨p.entry + 120, 4, []⟩,
   ⟨p.entry + 124, 4, []⟩]

theorem badState (e : Loaded load a) (c : Epilogue a (original a) s)
    (out : reg s 23 = a.b.output) (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 120) (zero : reg s 10 = 0) :
    ∃ t, Runs a (badStateLog (buffers a)) s t ∧ Publish a (original a) t 5 0 := by
  have p30 := c.atPC (off := 120) pc
  let u31 := opd28000a0 s
  have r30 := site30 e p30
  have p31 : At a u31 124 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  have r31 := site31 e p31
  refine ⟨op1400001b u31,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩,out,?_,rfl,zero⟩⟩
  · have run := r30.append r31
    simp only [observe,List.cons_append,List.nil_append] at run
    exact run
  · change u31.pc + 108 = _
    rw [p31.pc,BitVec.add_assoc]; rfl

def badStreamLog (p : Buffers) : List Event :=
  [⟨p.entry + 128, 4, []⟩,
   ⟨p.entry + 132, 4, []⟩]

theorem badStream (e : Loaded load a) (c : Epilogue a (original a) s)
    (out : reg s 23 = a.b.output) (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 128) (zero : reg s 10 = 0) :
    ∃ t, Runs a (badStreamLog (buffers a)) s t ∧ Publish a (original a) t 4 0 := by
  have p32 := c.atPC (off := 128) pc
  let u33 := opd2800080 s
  have r32 := site32 e p32
  have p33 : At a u33 132 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  have r33 := site33 e p33
  refine ⟨op14000019 u33,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩,out,?_,rfl,zero⟩⟩
  · have run := r32.append r33
    simp only [observe,List.cons_append,List.nil_append] at run
    exact run
  · change u33.pc + 100 = _
    rw [p33.pc,BitVec.add_assoc]; rfl


end Quic.PeerStream.ARM64
