import Proofs.QuicStreamNewX86AllocPath
import Proofs.QuicAllocSlotX86Baseline

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

structure Certificate (s t : Cpu) (p : Quic.AllocSlot.Registered.Public)
    (es : List Quic.AllocSlot.Registered.Event) : Prop where
  result : bytes t.mem = Quic.AllocSlot.Registered.referenceBytes (bytes s.mem) p
  outside : ∀ i, ¬ Quic.AllocSlot.Registered.Changed p i → bytes t.mem i = bytes s.mem i
  scope : ∀ x ∈ es, Quic.AllocSlot.Registered.permitted p Quic.AllocSlot.X86_64.image.length 8 x
  limit : es.length ≤ 7 * p.count + 1600

theorem certificate {es : List Quic.AllocSlot.Registered.Event}
    (h : Quic.AllocSlot.X86_64.LoadedEntry a.calls.alloc s)
    (steps : Quic.AllocSlot.X86_64.Steps a.calls.alloc.actualEntry es s t)
    (pc : t.rip = Quic.AllocSlot.Registered.returnPC a.calls.alloc) :
    Certificate s t (Quic.AllocSlot.X86_64.key a.calls.alloc.actualEntry s) es := by
  cases os
  · have eq : Equal (Quic.AllocSlot.Registered.requirements (Quic.AllocSlot.X86_64.registered .linux)) :=
      Quic.AllocSlot.X86_64.linux_equal
    exact ⟨eq.referenceOutput a.calls.alloc s es t h ⟨steps,pc⟩,
      eq.memoryBounds.1 a.calls.alloc s es t h ⟨steps,pc⟩,
      eq.memoryBounds.2 a.calls.alloc s es t h ⟨steps,pc⟩,
      eq.terminationAndBounds.2 a.calls.alloc s es t h ⟨steps,pc⟩⟩
  · have eq : Equal (Quic.AllocSlot.Registered.requirements (Quic.AllocSlot.X86_64.registered .windows)) :=
      Quic.AllocSlot.X86_64.windows_equal
    exact ⟨eq.referenceOutput a.calls.alloc s es t h ⟨steps,pc⟩,
      eq.memoryBounds.1 a.calls.alloc s es t h ⟨steps,pc⟩,
      eq.memoryBounds.2 a.calls.alloc s es t h ⟨steps,pc⟩,
      eq.terminationAndBounds.2 a.calls.alloc s es t h ⟨steps,pc⟩⟩
  · have eq : Equal (Quic.AllocSlot.Registered.requirements (Quic.AllocSlot.X86_64.registered .macos)) :=
      Quic.AllocSlot.X86_64.macos_equal
    exact ⟨eq.referenceOutput a.calls.alloc s es t h ⟨steps,pc⟩,
      eq.memoryBounds.1 a.calls.alloc s es t h ⟨steps,pc⟩,
      eq.memoryBounds.2 a.calls.alloc s es t h ⟨steps,pc⟩,
      eq.terminationAndBounds.2 a.calls.alloc s es t h ⟨steps,pc⟩⟩

end Quic.StreamNew.X86_64
