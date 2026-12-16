import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossX86RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RecordCert
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {i : Nat} {item : Expected.Slot}

theorem RecordStart.admit (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d)
    (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    Nonempty (RecordAt.X86_64.LoadedEntry (recordOS os) (recordLoad (d.load .record)) s) := by
  have site := h.window e z
  have linked := h.linked e z
  have fit := h.core e z valid atSlot
  have position := (h.lookup e valid atSlot).position
  have ret : s.mem.readSize .q s.regs.rsp = continuation (d.load .record) := by
    rw [continuation_eq (bound_calls e d)];exact h.link
  have out := h.output_ptr
  cases os <;> exact ⟨⟨a.readable,a.writable,a.executable,fit,position,ret,linked,site.1,z.window,
    by rw [out];exact site.2⟩⟩

end Quic.DetectLoss.Machine.X86_64
