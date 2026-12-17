import Proofs.QuicStreamFreeX86HeapPath
import Proofs.QuicStreamFreeRelease
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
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

theorem stackMod (e : Loaded load a) : (buffers a).sp.toNat % 8 = 0 := by
  have h : (buffers a).sp.toNat % 16 = 8 := e.stackAligned
  omega

theorem return_address (e : Loaded load a) (rx : Bool) :
    (heapArgs (buffers a) rx).continuation =
      Quic.HeapFree.Registered.returnPC (a.calls.release rx) := by
  have eq := e.link.releasePC e.incoming.1 rx
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [← entry] at eq
  rw [Quic.HeapFree.Registered.returnPC,eq]
  cases os <;> cases rx <;> simp only [heapArgs,BitVec.add_assoc] <;> rfl

end Quic.StreamFree.X86_64
