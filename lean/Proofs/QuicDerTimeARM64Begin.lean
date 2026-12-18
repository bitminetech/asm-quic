import Proofs.QuicDerTimeARM64Zone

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

def initializeLog (b : Buffers) : List Event :=
  [⟨b.entry + 108,4,[]⟩,
   ⟨b.entry + 112,4,[]⟩]

theorem initializeLoop {n : Nat} (e : Loaded load a) (c : CheckedZone a s n 108) :
    ∃ t, Runs a (initializeLog a.b) s t ∧ Iteration a t n 0 116 := by
  have pos : a.b.cursor = position a.b n 0 := by
    simp [position,offset]
  have h := c.active
  have p := h.atPC
  let u28 := op9101c3f5 s
  have r27 := site27 e p
  have p28 : At a u28 112 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u29 := op910283f6 u28
  have r28 := site28 e p28
  have p29 : At a u29 116 := by
    refine ⟨?_,p28.live,p28.frame⟩
    change u28.pc + 4 = _
    rw [p28.pc,BitVec.add_assoc]
    rfl
  have run := r27.append (r28)
  refine ⟨u29,run,⟨?_,c.width,?_,?_,c.tag,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,
    h.bank,?_,p29,h.stack⟩
  · exact c.pos.trans pos
  · change s.sp + 112 = _
    rw [h.stack,Buffers.field,stageBase,BitVec.add_assoc];rfl
  · change s.sp + 160 = _
    rw [h.stack,stageBase,BitVec.add_assoc];rfl
  · intro i hi; omega

end Quic.DerTime.ARM64
