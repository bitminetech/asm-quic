import Expected.QuicDiscardSpaceARM64FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeARM64
import Proofs.QuicDiscardSpaceARM64FreeAccess
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



variable {d : Children l} {k : BufferKind}
open Quic.HeapAlloc (Heap readLE)

theorem FreeStart.admit (h : FreeStart a k s) (e : Loaded l a) (z : FreeEnv a d)
    (heap : Heap (arena a s) (buffers a).extent)
    (valid : ValidPayload heap (freePayload a s)) :
    HeapFree.ARM64.LoadedEntry (d.load k.site) (h.invocation heap) := by
  have args := h.args e d heap
  have entry := destination (bound_calls e d) k.site
  have lease := free_leases e.geometry (initial_align e) z.text k

  refine ⟨h.pc.trans entry.symm,h.running,h.code z,?_,?_,h.valid heap valid _,?_,?_,?_⟩
  · rw [args];exact h.linked e z
  · rw [args,← show os.profile.stack = 0 by cases os <;> rfl];exact lease
  · change s.sp.toNat % 16 = 0
    rw [h.sp,← show (buffers a).childSP os.profile = frame (buffers a)
      from record_sp (buffers a) d]
    exact record_align e
  · rw [args]
    intro v w read
    exact h.writes.readable v w (e.readable _ _ (read.imp_right fun fit => .inr (free_input e.geometry fit)))
  · rw [args]
    intro v w write
    exact (h.writes.writeable v w).trans (e.writable _ _ (.inl write))

end Quic.DiscardSpace.Machine.ARM64
