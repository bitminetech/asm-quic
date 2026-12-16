import Expected.QuicDiscardSpaceRISCV64FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeRISCV64
import Proofs.QuicDiscardSpaceRISCV64FreeStart
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l} {k : BufferKind}
open Quic.HeapAlloc (Heap readLE)

theorem FreeStart.linked (h : FreeStart a k s) (e : Loaded l a)  :
    HeapFree.Registered.Linked (d.load k.site) (freeBuffers (buffers a) d k) (mappedRead a.physical s) := by
  have im : readsImage (mappedRead a.physical s) (buffers a).entry (fetchImage .linuxRV) := by
    let p := buffers a
    have orig : readsImage (mappedRead a.physical a.initial) p.entry (fetchImage .linuxRV) := by
      rw [show p.entry = l.actualEntry from buffer_entry e];exact e.wrapperCode
    intro i hi
    let v := p.entry + BitVec.ofNat 64 i
    have fit : i + 1 ≤ (p.code .linuxRV).size := hi
    have area : (p.code .linuxRV).Contains v :=
      offset_in e.geometry.codeValid
        (show inside (p.code .linuxRV) p.entry (fetchImage .linuxRV).length from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
    have fixed := h.fixed.2 _ (e.codeProtected _ area)
    change mappedRead a.physical s v = _
    rw [← orig i hi]
    change _ = mappedRead a.physical a.initial v
    unfold mappedRead
    rw [fixed]
  exact (bound_calls e d).free_linked e.geometry im k

theorem free_input (g : Geometry .linuxRV p) {v : Address} {w : Nat}
    (fit : HeapFree.Registered.inside (p.outputRegion .linuxRV) v w) :
    HeapFree.Registered.inside (p.stackRead .linuxRV) v w :=
  g.stack_read ⟨Nat.le_trans g.local_word.1 fit.1,Nat.le_trans fit.2 g.local_word.2⟩

theorem free_read (e : Loaded l a) {v : Address} {w : Nat}
    (h : HeapFree.RISCV64.siteRead (freeBuffers (buffers a) d k) v w) :
    canRead (buffers a) v w :=
  ⟨.inr (.inr h.1),h.2.1,h.2.2.imp_right fun off => .inr (free_input e.geometry off)⟩

theorem free_write {v : Address} {w : Nat}
    (h : HeapFree.RISCV64.siteWrite (freeBuffers (buffers a) d k) v w) :
    canWrite (buffers a) v w := by
  rcases h with ⟨⟨rfl,al⟩|⟨rfl,al⟩,inside⟩
  · exact ⟨.inr (.inl rfl),al,.inl inside⟩
  · exact ⟨.inr (.inr rfl),al,.inl inside⟩

theorem free_aligned (e : Loaded l a) (d : Children l) (k : BufferKind) :
    (d.load k.site).actualEntry.toNat % 4 = 0 := by
  rw [destination (bound_calls e d)]
  have aligned := e.codeAligned
  unfold childEntry
  rw [buffer_entry e,BitVec.toNat_add,BitVec.toNat_ofNat]
  have offset : k.site.target .linuxRV % 4 = 0 := by cases k <;> decide
  omega

theorem free_resume (e : Loaded l a) (d : Children l) (k : BufferKind) :
    Sail.BitVec.access (HeapFree.Registered.returnPC (d.load k.site)) 0 = 0#1 := by
  change Sail.BitVec.access (continuation (d.load k.site)) 0 = 0#1
  rw [continuation_eq (bound_calls e d)]
  unfold linkPC
  rw [buffer_entry e]
  exact address_aligned e _ (by cases k <;> decide)

end Quic.DiscardSpace.Machine.RISCV64
