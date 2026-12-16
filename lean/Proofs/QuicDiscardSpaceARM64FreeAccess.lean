import Expected.QuicDiscardSpaceARM64FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeARM64
import Proofs.QuicDiscardSpaceARM64FreeStart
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

theorem FreeStart.linked (h : FreeStart a k s) (e : Loaded l a) (z : FreeEnv a d) :
    HeapFree.Registered.Linked (d.load k.site) (freeBuffers (buffers a) d k) s.mem.read8 := by
  have im : readsImage s.mem.read8 (buffers a).entry (fetchImage os.profile) := by
    let p := buffers a
    intro i hi
    rw [h.writes.outside _ (e.geometry.protect_code (address_inside _ e.geometry.codeValid hi))]
    exact z.wrapper i hi
  exact (bound_calls e d).free_linked e.geometry im k

theorem free_input (g : Geometry os.profile p) {v : Address} {w : Nat}
    (fit : HeapFree.Registered.inside (p.outputRegion os.profile) v w) :
    HeapFree.Registered.inside (p.stackRead os.profile) v w :=
  g.stack_read ⟨Nat.le_trans g.local_word.1 fit.1,Nat.le_trans fit.2 g.local_word.2⟩

theorem FreeEnv.untouched (z : FreeEnv a d) (k : BufferKind) (i : Nat)
    (hi : i < HeapFree.ARM64.image.length) :
    ¬ mutable os.profile (buffers a) ((d.load k.site).actualEntry + BitVec.ofNat 64 i) := by
  obtain ⟨valid,ram,stack,_⟩ := z.text.regions k
  have inside := offset_in valid
    (show HeapFree.Registered.inside (Region.mk (d.load k.site).actualEntry HeapFree.ARM64.image.length)
      (d.load k.site).actualEntry HeapFree.ARM64.image.length from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  rintro (st|sp)
  · exact ram _ st inside
  · exact stack _ (stack_in sp) inside

theorem FreeStart.code (h : FreeStart a k s) (z : FreeEnv a d) :
    HeapFree.ARM64.HasImage (d.load k.site).actualEntry s.mem :=
  h.writes.callee (z.image k) (z.untouched k)

end Quic.DiscardSpace.Machine.ARM64
