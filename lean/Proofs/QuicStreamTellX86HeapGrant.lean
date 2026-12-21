import Proofs.QuicStreamTellX86HeapData
import Proofs.QuicStreamTellX86HeapUnique
import Proofs.QuicHeapFreeX86
import Proofs.QuicStreamTellHeapFacts

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)
open Quic.TPRead.Registered (readsImage)

variable {off : Nat} {h : Heap (localBytes a.b m) a.b.extent} {block : Block}

namespace AtHeap

variable (k : AtHeap a m slots off s) (e : Loaded l a)

include k e

open Quic.StreamAdvance.X86_64 (MemoryFrame bytes_address)

omit e in
theorem image (z : HeapImage a) :
    Quic.HeapFree.X86_64.HasImage (a.b.child .heapFree) s.mem := by
  apply z.image _
  intro v hit
  have eq := k.launched.frame.outside _ (z.span.protectedData _ hit)
  exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))

theorem granted (z : HeapImage a) (pick : allocatedBlock h off = some block) :
    Quic.HeapFree.X86_64.LoadedEntry (a.calls (heapSite os.profile)) (k.child e h) := by
  have g := e.geometry
  have span := z.span
  have base := heapTarget e.located
  have lease := span.leases g e.incoming.1 e.located e.link
  have size : StreamFree.Registered.heapText os.profile = Quic.HeapFree.X86_64.image.length := by cases os <;> rfl
  have stack : os.profile.stack = 8 := by cases os <;> rfl
  rw [size,stack] at lease
  have frame := k.launched.frame
  have full : readsImage s.mem.read a.b.entry (fetchImage os.profile) :=
    by have text := (frame.text e).wrapper;cases os <;> exact text
  have linked := e.located.heapLinked e.link e.incoming.1 g full
  have pc := k.launched.pc
  have link := k.launched.link
  rw [resume_eq e] at link
  refine ⟨pc.trans base.symm,k.launched.live,?_,?_,?_,k.valid e pick,?_,?_,k.launched.direction,?_,?_,?_,?_⟩
  · rw [base];exact k.image z
  · rw [k.args e];exact linked
  · rw [k.args e];exact lease
  · rw [k.args e]
    intro v live
    apply e.readable
    rcases live with h|h|h
    · exact .inl h
    · exact .inr (.inr (.inr (submem (Geometry.scratchStack _ _) (submem g.releaseCell h))))
    · exact .inr (.inr (.inr (submem g.childStack (by rw [stack];exact h))))
  · rw [k.args e]
    exact fun v hit => e.writable v (.inl hit)
  · change s.regs.rsp.toNat % 16 = 8
    rw [k.launched.sp];exact g.nested_aligned.trans stack
  · intro i hi
    rw [base]
    exact (z.executable _ (by
      have pos := offset_in z.span.valid (r := heapCode os.profile a.b)
        (a := a.b.child .heapFree) (w := StreamFree.Registered.heapText os.profile)
        ⟨Nat.le_refl _,Nat.le_refl _⟩ (d := i) (by rw [size];exact hi)
      exact pos)).1
  · intro i hi
    rw [base]
    have len := Quic.HeapFree.X86_64.site_bound hi
    exact (z.executable _ (offset_in z.span.valid
      (a := a.b.child .heapFree) (w := StreamFree.Registered.heapText os.profile)
      ⟨Nat.le_refl _,Nat.le_refl _⟩ (d := i) (by rw [size];exact len))).2
  · exact (e.executable _ (heapResume g e.incoming.1 e.located e.link)).2

end AtHeap

end Quic.StreamTell.X86_64
