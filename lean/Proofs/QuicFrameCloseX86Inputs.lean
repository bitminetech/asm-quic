import Proofs.QuicFrameCloseX86StoreFold
import Proofs.QuicFrameCloseDrainInputs
namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem drainInputs (e : Loaded load a) (h : DrainReady a s) {code : Address}
    (value : wordAt (bytes s.mem) (a.b.peer os.profile) = code) :
    DrainInputs os.profile a.b (original a) code (s.mem.readSize .q) := by
  apply inputsOfView e.geometry h.held.view h.held.frame.outside value
  intro v fit
  exact read_word _ _ fit

theorem lifeAtEntry (h : DrainReady a s) {code : Address} (i : DrainInputs os.profile a.b (original a) code (s.mem.readSize .q)) :
    Quic.ConnDrain.X86_64.lifecycle s = (snapshot a.b (original a)).state := by
  change (s.mem.readSize .q) (s.regs.rdi + 8) = _
  rw [h.conn]
  exact i.state

end Quic.FrameClose.X86_64
