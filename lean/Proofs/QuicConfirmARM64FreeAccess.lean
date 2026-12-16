import Expected.QuicConfirmARM64FreeEnv
import Proofs.QuicConfirmFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeARM64
import Proofs.QuicConfirmARM64FreeStart
import Proofs.QuicConfirmGeometry

namespace Quic.Confirm.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



variable {d : Children l}
open Quic.HeapAlloc (Heap readLE)
open Quic.DiscardSpace.Registered (ValidPayload)

theorem FreeStart.linked (h : FreeStart a s) (e : Loaded l a) (z : FreeEnv a d) :
    HeapFree.Registered.Linked (d.load Site.tls) (freeBuffers (buffers a) d) s.mem.read8 := by
  have im : readsImage s.mem.read8 (buffers a).entry (fetchImage os.profile) := by
    let p := buffers a
    intro i hi
    rw [h.writes.outside _ (e.geometry.protect_code (address_inside _ e.geometry.codeValid hi))]
    exact z.wrapper i hi
  exact (bound_calls e d).free_linked e.geometry im

theorem free_input (g : Geometry os.profile p) {v : Address} {w : Nat}
    (fit : HeapFree.Registered.inside (p.outputRegion os.profile) v w) :
    HeapFree.Registered.inside (p.stackRead os.profile) v w :=
  g.stack_read ⟨Nat.le_trans g.free_word.1 fit.1,Nat.le_trans fit.2 g.free_word.2⟩

theorem FreeEnv.untouched (z : FreeEnv a d) (i : Nat)
    (hi : i < HeapFree.ARM64.image.length) :
    ¬ mutable os.profile (buffers a) ((d.load Site.tls).actualEntry + BitVec.ofNat 64 i) := by
  obtain ⟨valid,ram,stack,_⟩ := z.text.regions
  have inside := offset_in valid
    (show HeapFree.Registered.inside (Region.mk (d.load Site.tls).actualEntry HeapFree.ARM64.image.length)
      (d.load Site.tls).actualEntry HeapFree.ARM64.image.length from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  rintro (st|sp)
  · exact ram _ st inside
  · exact stack _ (stack_in sp) inside

theorem FreeStart.code (h : FreeStart a s) (z : FreeEnv a d) :
    HeapFree.ARM64.HasImage (d.load Site.tls).actualEntry s.mem :=
  h.writes.callee (z.image) (z.untouched)

end Quic.Confirm.Machine.ARM64
