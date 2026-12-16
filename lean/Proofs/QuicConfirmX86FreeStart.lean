import Expected.QuicConfirmX86FreeEnv
import Proofs.QuicConfirmFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeX86
import Proofs.QuicConfirmX86Request
import Proofs.QuicConfirmGeometry

namespace Quic.Confirm.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



variable {d : Children l}
open Quic.HeapAlloc (Heap readLE)
open Quic.DiscardSpace.Registered (ValidPayload)


theorem initial_align (e : Loaded l a) :
    (buffers a).sp.toNat % 16 = os.profile.stack := by cases os <;> exact e.stackAligned

theorem free_align (e : Loaded l a) : ((buffers a).childSP os.profile).toNat % 16 = 8 := by
  cases os <;> exact e.geometry.child_align e.stackAligned

theorem free_sp (p : Buffers) (os : OS) :
    p.childSP os.profile = frame p - 8 := by
  exact child_sp p os

structure FreeStart (a : Invocation os) (s : Cpu) : Prop extends Launched a Site.tls s where
  connPtr : s.regs.rbx = connection a
  state : s.regs.rdi = (buffers a).state
  source : s.regs.rsi = ((buffers a).freeArg os.profile)

def freePayload (a : Invocation os) (s : Cpu) : Nat :=
  readLE (bytes s.mem) ((buffers a).freeArg os.profile).toNat 8

theorem FreeStart.pointer (h : FreeStart a s) :
    s.regs.rdi = (buffers a).state := by
  exact h.state

def FreeStart.invocation (h : FreeStart a s)
    (heap : Heap (arena a s) (buffers a).extent) : HeapFree.X86_64.Invocation :=
  ⟨s,(buffers a).extent,
    Quic.StreamDropRx.viewHeap heap (by rw [h.pointer]; exact fun _ _ => rfl),a.readable,a.writable,a.executable⟩

theorem FreeStart.args (h : FreeStart a s) (e : Loaded l a) (d : Children l)
    (heap : Heap (arena a s) (buffers a).extent) :
    HeapFree.X86_64.buffers (d.load Site.tls).actualEntry (h.invocation heap) =
      freeBuffers (buffers a) d := by
  have ret := continuation_eq (bound_calls e d) Site.tls

  dsimp only [HeapFree.X86_64.buffers,invocation,freeBuffers]
  rw [h.state,h.source,ret,← h.link,h.sp]
  have sp : (buffers a).childSP os.profile = frame (buffers a) - 8 := free_sp _ os
  rw [sp]

theorem FreeStart.valid (h : FreeStart a s) (heap : Heap (arena a s) (buffers a).extent)
    (v : ValidPayload heap (freePayload a s)) (base : Address) :
    HeapFree.Registered.validOffset (bytes s.mem)
      (HeapFree.X86_64.buffers base (h.invocation heap)) (h.invocation heap).heap := by
  have src : s.regs.rsi = (buffers a).freeArg os.profile := by
    exact h.source

  unfold HeapFree.Registered.validOffset
  have off : HeapFree.Registered.offsetWord (bytes s.mem)
      (HeapFree.X86_64.buffers base (h.invocation heap)) = freePayload a s := by
    change readLE (bytes s.mem) (s.regs.rsi).toNat 8 = _
    rw [src];rfl
  rw [off]
  rcases v with nil | ⟨b,pick⟩
  · exact .inl nil
  · refine .inr ⟨b,?_⟩
    exact pick

end Quic.Confirm.Machine.X86_64
