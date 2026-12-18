import Proofs.QuicPeerStreamX86Finish

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def badStateLog (p : Buffers) : List Event :=
  [⟨p.entry + 105, 5, []⟩,
   ⟨p.entry + 110, 2, []⟩]

theorem badState (e : Loaded load a) (c : Epilogue a (original a) s)
    (out : s.regs.r13 = a.b.output) (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 105) (zero : s.regs.rcx = 0) :
    ∃ t, Runs a (badStateLog (buffers a)) s t ∧ Publish a (original a) t 5 0 := by
  have p31 := c.atPC (off := 105) pc
  let u32 := opb805000000 s
  have r31 := site31 e p31
  have p32 : At a u32 110 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p31.pc,BitVec.add_assoc]
    rfl
  have r32 := site32 e p32 (by
    rw [p32.pc,BitVec.add_assoc,BitVec.add_assoc]; exact publish_pc e)
  refine ⟨opeb69 u32,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp⟩,out,?_,rfl,zero⟩⟩
  · have run := r31.append r32
    simp only [observe,List.cons_append,List.nil_append,p31.pc,p32.pc] at run
    exact run
  · change u32.rip + 2 + 105 = _
    rw [p32.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl

def badStreamLog (p : Buffers) : List Event :=
  [⟨p.entry + 112, 5, []⟩,
   ⟨p.entry + 117, 2, []⟩]

theorem badStream (e : Loaded load a) (c : Epilogue a (original a) s)
    (out : s.regs.r13 = a.b.output) (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 112) (zero : s.regs.rcx = 0) :
    ∃ t, Runs a (badStreamLog (buffers a)) s t ∧ Publish a (original a) t 4 0 := by
  have p33 := c.atPC (off := 112) pc
  let u34 := opb804000000 s
  have r33 := site33 e p33
  have p34 : At a u34 117 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  have r34 := site34 e p34 (by
    rw [p34.pc,BitVec.add_assoc,BitVec.add_assoc]; exact publish_pc e)
  refine ⟨opeb62 u34,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp⟩,out,?_,rfl,zero⟩⟩
  · have run := r33.append r34
    simp only [observe,List.cons_append,List.nil_append,p33.pc,p34.pc] at run
    exact run
  · change u34.rip + 2 + 98 = _
    rw [p34.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl


end Quic.PeerStream.X86_64
