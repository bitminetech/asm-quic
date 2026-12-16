import Expected.QuicDiscardSpaceX86FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeX86
import Proofs.QuicDiscardSpaceX86FreeAccess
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

theorem FreeStart.admit (h : FreeStart a k s) (e : Loaded l a) (z : FreeEnv a d)
    (heap : Heap (arena a s) (buffers a).extent)
    (valid : ValidPayload heap (freePayload a s)) :
    HeapFree.X86_64.LoadedEntry (d.load k.site) (h.invocation heap) := by
  have args := h.args e d heap
  have entry := destination (bound_calls e d) k.site
  have lease := free_leases e.geometry (initial_align e) z.text k

  have size : os.profile.stack = 8 := by cases os <;> rfl
  refine ⟨h.pc.trans entry.symm,h.running,h.code z,?_,?_,h.valid heap valid _,?_,?_,
    (congrArg Prod.fst h.fixed).trans e.directionClear,?_,z.executable k,z.canonicalPC k,?_⟩
  · rw [args];exact h.linked e
  · rw [args,← size];exact lease
  · rw [args,← size]
    intro v read
    apply e.readable
    rcases read with state|off|child
    · exact .inl state
    · exact .inr (.inr (stack_in (e.geometry.in_stack off)))
    · exact .inr (.inr (e.geometry.in_child child))
  · rw [args];exact fun v st => e.writable v (.inl st)
  · change s.regs.rsp.toNat % 16 = 8
    rw [h.sp,← show (buffers a).childSP os.profile = frame (buffers a) - 8
      from record_sp (buffers a) d]
    exact record_align e
  · change canonical (continuation (d.load k.site)) = true
    rw [continuation_eq (bound_calls e d)]
    exact canonical_code e (resumeOffset k.site) (by cases k <;> decide)

end Quic.DiscardSpace.Machine.X86_64
