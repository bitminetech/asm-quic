import Proofs.QuicDerTimeX86Zone

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def initializeLog (b : Buffers) : List Event :=
  [⟨b.entry + 96,5,[]⟩]

theorem initializeLoop {n : Nat} (e : Loaded load a) (c : CheckedZone a s n 96) :
    ∃ t, Runs a (initializeLog a.b) s t ∧ Iteration a t n 0 101 := by
  have pos : a.b.cursor = position a.b n 0 := by
    simp [position,offset]
  have h := c.active
  have p := h.atPC
  let u27 := op4c8d642410 s
  have r26 := site26 e p
  have p27 : At a u27 101 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r26
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  refine ⟨u27,run,⟨?_,c.width,?_,c.tag,h.ambient⟩,
    h.bank,?_,p27,h.stack⟩
  · exact c.pos.trans pos
  · change s.regs.rsp + 16 = _
    rw [h.stack,Buffers.field,stageBase];rfl
  · intro i hi; omega

end Quic.DerTime.X86_64
