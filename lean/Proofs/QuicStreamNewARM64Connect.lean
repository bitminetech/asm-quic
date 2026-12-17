import Proofs.QuicStreamNewARM64Push
import Proofs.QuicStreamNewProgress

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def connectLog (p : Buffers) : List Event :=
  [⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 32, 4, []⟩]

theorem connect (e : Loaded load a) (c : Pushed a s 12 28) :
    ∃ t, Runs a (connectLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.pc = (buffers a).entry + 36 ∧ reg t 21 = (buffers a).offset := by
  obtain ⟨view,spill⟩ := c.saving.done
  have off : reg s 1 = (buffers a).offset := c.kept 1 (by decide)
  have st : reg s 0 = (buffers a).state := c.kept 0 (by decide)
  have p7 : At a s 28 := c.atPC
  let u8 := opaa0003fb s
  have r7 := site7 e p7
  have p8 : At a u8 32 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s.pc + 4 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := opaa0103f5 u8
  have r8 := site8 e p8
  have p9 : At a u9 36 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u8.pc + 4 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl

  exact ⟨u9,r7.append r8,⟨p9.frame,view,spill,p9.live,c.vector,c.thread,c.fpsr,
    ⟨c.kept 18 (by decide),c.kept 31 (by decide)⟩,c.sp,st⟩,p9.pc,off⟩

end Quic.StreamNew.ARM64
