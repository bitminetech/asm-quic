import Expected.QuicDiscardSpaceARM64FreeRun
import Expected.QuicDiscardSpaceARM64FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeARM64
import Proofs.QuicDiscardSpaceARM64FreeAdmit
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
variable {es : List Event} {heap : Heap (arena a s) (buffers a).extent}

def FreeStart.trace (h : FreeStart a k s) (d : Children l)
    (heap : Heap (arena a s) (buffers a).extent) :=
  HeapFree.ARM64.traceFor (m := bytes s.mem)
    (HeapFree.ARM64.buffers (d.load k.site).actualEntry (h.invocation heap)) (h.invocation heap).heap

structure FreeEffect (d : Children l) (h : FreeStart a k s)
    (heap : Heap (arena a s) (buffers a).extent) (t : State) : Prop where
  run : FreeRun d k s (h.trace d heap) t
  scope : HeapFree.ARM64.Scoped
    (HeapFree.ARM64.buffers (d.load k.site).actualEntry (h.invocation heap)) (h.trace d heap)
  bound : (h.trace d heap).length ≤ 2400
  memory : bytes t.mem = HeapFree.Registered.outputBytes (bytes s.mem)
    (HeapFree.ARM64.buffers (d.load k.site).actualEntry (h.invocation heap)) (h.invocation heap).heap
  sp : t.sp = s.sp
  live : t.status = .Running
  regs : ∀ j : BitVec 5, 18 ≤ j.toNat → t.regs.read j = s.regs.read j
  vec : t.vregs = s.vregs
  status : reg t 0 = 0

theorem FreeStart.total (h : FreeStart a k s) (e : Loaded l a) (z : FreeEnv a d)
    (valid : ValidPayload heap (freePayload a s)) : ∃ t, FreeEffect d h heap t := by
  have entry := h.admit e z heap valid
  cases os with
  | linux =>
    obtain ⟨t,w⟩ := HeapFree.ARM64.witness (os := .linux) entry
    obtain ⟨_,sp,live,regs,env⟩ := w.abi
    exact ⟨t,⟨w.run,w.scope,w.bound,w.bytes,sp,live,regs,env,w.status⟩⟩
  | windows =>
    obtain ⟨t,w⟩ := HeapFree.ARM64.witness (os := .windows) entry
    obtain ⟨_,sp,live,regs,env⟩ := w.abi
    exact ⟨t,⟨w.run,w.scope,w.bound,w.bytes,sp,live,regs,env,w.status⟩⟩
  | macos =>
    obtain ⟨t,w⟩ := HeapFree.ARM64.witness (os := .macos) entry
    obtain ⟨_,sp,live,regs,env⟩ := w.abi
    exact ⟨t,⟨w.run,w.scope,w.bound,w.bytes,sp,live,regs,env,w.status⟩⟩

theorem FreeEffect.unique (h : FreeStart a k s) (e : Loaded l a) (z : FreeEnv a d)
    (valid : ValidPayload heap (freePayload a s)) (w : FreeEffect d h heap t)
    {u : State} (path : FreeRun d k s es u) : es = h.trace d heap ∧ u = t := by
  have entry := h.admit e z heap valid
  apply HeapFree.ARM64.first_return_unique path.1 w.run.1 (path.2.trans w.run.2.symm)
  exact fun i eq => HeapFree.ARM64.return_outside entry i (path.2.symm.trans eq)

end Quic.DiscardSpace.Machine.ARM64
