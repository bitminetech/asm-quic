import Expected.QuicDiscardSpaceRISCV64FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeRISCV64
import Proofs.QuicDiscardSpaceRISCV64FreeAccess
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

theorem FreeStart.admit (h : FreeStart a k s) (e : Loaded l a) (z : FreeEnv a d)
    (heap : Heap (arena a s) (buffers a).extent)
    (valid : ValidPayload heap (freePayload a s)) :
    HeapFree.RISCV64.LoadedEntry (d.load k.site) (h.invocation heap) := by
  have args := h.args e d heap
  have entry := destination (bound_calls e d) k.site
  have lease := free_leases e.geometry e.stackAligned z.text k

  have fixed : CallFrame a s := h.fixed
  have wr : ∀ v w, HeapFree.RISCV64.siteWrite
      (HeapFree.RISCV64.buffers (d.load k.site).actualEntry (h.invocation heap)) v w →
      canWrite (buffers a) v w := by
    rw [args]
    exact fun _ _ used => free_write used
  have ra : s.regs.get? .x1 = some (linkPC (buffers a) k.site) := h.link
  refine ⟨h.pc.trans (congrArg some entry.symm),?_,?_,?_,?_,?_,h.valid heap valid _,
    free_aligned e d k,?_,ra.trans (congrArg some (continuation_eq (bound_calls e d) k.site).symm),
    free_resume e d k,fun v q w used => e.writeInjective v q w (wr v w used),
    fun v w used => e.writeLinear v w (wr v w used),fun v w used => e.writesApart v w (wr v w used),
    fun t f => e.live t (fixed.trans f),fun t f => e.translation t (fixed.trans f),
    fun i hi => (z.code k i hi).1,?_,fun t f => z.fetch k t (fixed.trans f),?_,
    fun t f v w used => e.stores t (fixed.trans f) v w (wr v w used)⟩
  · rw [args];exact h.state
  · rw [args];exact h.source
  · rw [args]
    change s.regs.get? .x2 = some ((buffers a).childSP .linuxRV)
    rw [show (buffers a).childSP .linuxRV = frame (buffers a) from guest_sp a d s]
    exact h.sp
  · rw [args];exact h.linked e
  · rw [args];exact lease
  · rw [args];exact record_align e
  · intro i hi
    obtain ⟨protectedCode,image⟩ := z.code k i hi
    let v := (d.load k.site).actualEntry + BitVec.ofNat 64 i
    change mappedRead a.physical s v = _
    refine Eq.trans ?_ image
    unfold mappedRead
    rw [← fixed.2 _ protectedCode]
  · rw [args]
    exact fun t f v w used => e.loads t (fixed.trans f) v w (free_read e used)

end Quic.DiscardSpace.Machine.RISCV64
