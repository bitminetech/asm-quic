import Expected.QuicDiscardSpaceX86FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeX86
import Proofs.QuicDiscardSpaceX86FreeStart
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



variable {d : Children l} {k : BufferKind}
open Quic.HeapAlloc (Heap readLE)

theorem FreeStart.linked (h : FreeStart a k s) (e : Loaded l a)  :
    HeapFree.Registered.Linked (d.load k.site) (freeBuffers (buffers a) d k) s.mem.read := by
  have im : readsImage s.mem.read (buffers a).entry (fetchImage os.profile) := by
    let p := buffers a
    apply h.writes.image
    · have same : fetchImage os.profile = x86Image := by cases os <;> rfl
      rw [same]
      simpa only [buffers,e.caller] using e.wrapperImage
    intro i hi
    exact e.geometry.protect_code (address_inside _ e.geometry.codeValid hi)
  exact (bound_calls e d).free_linked e.geometry im k

theorem free_input (g : Geometry os.profile p) {v : Address} {w : Nat}
    (fit : HeapFree.Registered.inside (p.outputRegion os.profile) v w) :
    HeapFree.Registered.inside (p.stackRead os.profile) v w :=
  g.stack_read ⟨Nat.le_trans g.local_word.1 fit.1,Nat.le_trans fit.2 g.local_word.2⟩

theorem FreeEnv.untouched (z : FreeEnv a d) (k : BufferKind) (i : Nat)
    (hi : i < HeapFree.X86_64.image.length) :
    ¬ mutable os.profile (buffers a) ((d.load k.site).actualEntry + BitVec.ofNat 64 i) := by
  obtain ⟨valid,ram,stack,_⟩ := z.text.regions k
  have inside := offset_in valid
    (show HeapFree.Registered.inside (Region.mk (d.load k.site).actualEntry HeapFree.X86_64.image.length)
      (d.load k.site).actualEntry HeapFree.X86_64.image.length from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  rintro (st|sp)
  · exact ram _ st inside
  · exact stack _ (stack_in sp) inside

theorem FreeStart.code (h : FreeStart a k s) (z : FreeEnv a d) :
    HeapFree.X86_64.HasImage (d.load k.site).actualEntry s.mem :=
  fun i hi => (h.writes _ (z.untouched k i hi)).trans (z.image k i hi)

end Quic.DiscardSpace.Machine.X86_64
