import Expected.QuicDiscardSpaceX86FreeRun
import Expected.QuicDiscardSpaceX86FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeX86
import Proofs.QuicDiscardSpaceX86FreeAdmit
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
variable {es : List Event} {heap : Heap (arena a s) (buffers a).extent}

def FreeStart.trace (h : FreeStart a k s) (d : Children l)
    (heap : Heap (arena a s) (buffers a).extent) :=
  HeapFree.X86_64.traceFor (m := bytes s.mem)
    (HeapFree.X86_64.buffers (d.load k.site).actualEntry (h.invocation heap)) (h.invocation heap).heap

structure FreeEffect (d : Children l) (h : FreeStart a k s)
    (heap : Heap (arena a s) (buffers a).extent) (t : Cpu) : Prop where
  run : FreeRun d k s (h.trace d heap) t
  scope : HeapFree.X86_64.Scoped
    (HeapFree.X86_64.buffers (d.load k.site).actualEntry (h.invocation heap)) (h.trace d heap)
  bound : (h.trace d heap).length ≤ 2400
  memory : bytes t.mem = HeapFree.Registered.outputBytes (bytes s.mem)
    (HeapFree.X86_64.buffers (d.load k.site).actualEntry (h.invocation heap)) (h.invocation heap).heap
  sp : t.regs.rsp = s.regs.rsp + 8
  live : t.ms = none
  regs : ∀ r, HeapFree.X86_64.preserved r → t.regs.get r = s.regs.get r
  env : ambient t = ambient s
  status : t.regs.rax = 0

theorem FreeStart.total (h : FreeStart a k s) (e : Loaded l a) (z : FreeEnv a d)
    (valid : ValidPayload heap (freePayload a s)) : ∃ t, FreeEffect d h heap t := by
  have entry := h.admit e z heap valid
  cases os with
  | linux =>
    obtain ⟨t,w⟩ := HeapFree.X86_64.witness (os := .linux) entry
    obtain ⟨_,sp,live,regs,env⟩ := w.abi
    exact ⟨t,⟨w.run,w.scope,w.bound,w.bytes,sp,live,regs,env,w.status⟩⟩
  | windows =>
    obtain ⟨t,w⟩ := HeapFree.X86_64.witness (os := .windows) entry
    obtain ⟨_,sp,live,regs,env⟩ := w.abi
    exact ⟨t,⟨w.run,w.scope,w.bound,w.bytes,sp,live,regs,env,w.status⟩⟩
  | macos =>
    obtain ⟨t,w⟩ := HeapFree.X86_64.witness (os := .macos) entry
    obtain ⟨_,sp,live,regs,env⟩ := w.abi
    exact ⟨t,⟨w.run,w.scope,w.bound,w.bytes,sp,live,regs,env,w.status⟩⟩

theorem FreeEffect.unique (h : FreeStart a k s) (e : Loaded l a) (z : FreeEnv a d)
    (valid : ValidPayload heap (freePayload a s)) (w : FreeEffect d h heap t)
    {u : Cpu} (path : FreeRun d k s es u) : es = h.trace d heap ∧ u = t := by
  have entry := h.admit e z heap valid
  apply HeapFree.X86_64.first_return_unique path.1 w.run.1 (path.2.trans w.run.2.symm)
  cases os with
  | linux => exact fun _ site eq => HeapFree.X86_64.return_outside (os := .linux) entry site (path.2.symm.trans eq)
  | macos => exact fun _ site eq => HeapFree.X86_64.return_outside (os := .macos) entry site (path.2.symm.trans eq)
  | windows => exact fun _ site eq => HeapFree.X86_64.return_outside (os := .windows) entry site (path.2.symm.trans eq)

end Quic.DiscardSpace.Machine.X86_64
