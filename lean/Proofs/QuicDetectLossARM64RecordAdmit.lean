import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossARM64RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RecordCert
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {i : Nat} {item : Expected.Slot}

theorem RecordStart.admit (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d)
    (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    RecordAt.ARM64.LoadedEntry (recordOS os) (recordLoad (d.load .record)) s := by
  have site := h.window e z
  have linked := h.linked e z
  have fit := h.core e z valid atSlot
  have position := (h.lookup e valid atSlot).position
  have ret : reg s 30 = continuation (d.load .record) := by
    rw [continuation_eq (bound_calls e d)];exact h.link
  have out : s.readReg64 (.gpr 2) = (buffers a).lookupOut os.profile := h.output_ptr
  have call := (h.writes.executable _ _).trans z.window
  have resume := (h.writes.executable _ _).trans z.resume
  cases os <;> exact ⟨fit,position,ret,linked,site.1,call,resume,by rw [out];exact site.2⟩

end Quic.DetectLoss.Machine.ARM64
