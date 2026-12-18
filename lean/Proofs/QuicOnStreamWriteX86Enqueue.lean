import Proofs.QuicOnStreamWriteX86CopyOut

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def enqueueLog (a : Invocation os) :=
  (initLog a.b a.x ++ payloadLog os a.b ++ copyCallLog a.b).map Observation.step ++
    [.copy (copyEvents a)]

theorem enqueue (e : Loaded load a) (c : Control a (allocatedArena a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 169) (live : Active a s)
    (value : s.regs.rax = BitVec.ofNat 64 a.x.chunk) (room : Space a.x) (more : 0 < a.x.count) :
    ∃ t, Route engine os.profile a.b (children a) (enqueueLog a) s t ∧
      (copyEvents a).length ≤ 7 * a.x.count + 9 ∧ Control a (copyArena a) t ∧
      Active a t ∧ t.regs.r12 = BitVec.ofNat 64 a.x.chunk ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 215 := by
  obtain ⟨v,run,k⟩ := to_copy e c pc live value room
  obtain ⟨t,h⟩ := copy_exec e k room more
  have allowed := ((init_scope e room).append (payload_scope e)).append (copyCall_scope e)
  have path := copy_route (congrArg some k.pc) h.witness
  exact ⟨t,.append (.block run allowed) path,h.bound,h.control e k room more⟩

end Quic.OnStreamWrite.X86_64
