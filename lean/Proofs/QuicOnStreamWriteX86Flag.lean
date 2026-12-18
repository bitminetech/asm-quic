import Proofs.QuicOnStreamWriteX86Lookup
import Proofs.QuicRxLimitsX86_64Flags

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem finish_pc (e : Loaded load a) : canonical (a.b.entry + 277) = true :=
  (e.executable _ ⟨a.b.code os.profile,by simp [Buffers.images],
    e.geometry.site (d := 277) (by rw [size];decide)⟩).2

theorem locator_cell (e : Loaded load a) :
    Cell os.profile a.b (frameBase a.b + 8) := by
  have eq : frameBase a.b + 8 = a.b.locator os.profile := by cases os <;> rfl
  rw [eq]
  exact ⟨Geometry.inStack e.geometry.outputFit,e.geometry.outputFit,
    subvalid e.geometry.scratch e.geometry.outputFit,e.geometry.locator.2.2⟩

theorem locator_addr (b : Buffers) (os : OS) :
    b.locator os.profile = frameBase b + 8 := by cases os <;> rfl

end Quic.OnStreamWrite.X86_64
