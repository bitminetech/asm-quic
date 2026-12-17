import Proofs.QuicStreamNewRequest
import Proofs.QuicStreamNewX86Connect
import Proofs.QuicStreamNewProgress

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def request (a : Invocation os) := requestBytes (bytes a.initial.mem) (buffers a)

theorem request_word (e : Loaded load a) (f : Framed a s) {d : Nat} (fit : d + 8 ≤ 24) :
    s.mem.readSize .q ((buffers a).offset + BitVec.ofNat 64 d) = BitVec.ofNat 64 (readLE (request a) d 8) := by
  have ok := subvalid e.geometry.offsetValid (e.geometry.requestInside fit)
  rw [read_word _ _ ok]
  exact e.geometry.requestWord fit f.outside

theorem offset_input (e : Loaded load a) (f : Framed a s) :
    s.mem.readSize .q (buffers a).offset = BitVec.ofNat 64 a.input.layout.base.conn := by
  have h := request_word e f (d := 0) (by decide)
  have k := Resources.connectionWord (p := buffers a) (mem := bytes a.initial.mem) a.input
  unfold request at h
  rw [k] at h
  rw [show (buffers a).offset + BitVec.ofNat 64 0 = (buffers a).offset by simp] at h
  exact h

end Quic.StreamNew.X86_64
