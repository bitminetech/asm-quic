import Proofs.QuicConnFreeX86HeapPath
import Proofs.QuicConnFreeX86Connect
import Proofs.QuicConnFreeRelease
import Proofs.QuicConnFreeX86Fetch
import Proofs.QuicConnFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem wrapper_bytes (e : Loaded load a) (f : Framed a s) :
    readsImage s.mem.read (buffers a).entry (fetchImage os.profile) := by
  have img : fetchImage os.profile = x86Image := by cases os <;> rfl
  rw [img]
  exact Framed.image e f

theorem return_address (e : Loaded load a) (rx : Site) :
    (heapArgs (buffers a) rx).continuation =
      Quic.HeapFree.Registered.returnPC (a.calls.heap rx) := by
  have eq := e.link.releasePC e.incoming.1 rx
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [← entry] at eq
  rw [Quic.HeapFree.Registered.returnPC,eq]
  cases os <;> cases rx <;> simp only [heapArgs,BitVec.add_assoc] <;> rfl

end Quic.ConnFree.X86_64
