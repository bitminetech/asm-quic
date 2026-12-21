import Proofs.QuicStreamTellARM64HeapData
import Proofs.QuicStreamTellARM64HeapUnique
import Proofs.QuicHeapFreeARM64
import Proofs.QuicStreamTellHeapFacts

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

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

open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)

omit e in
theorem image (z : HeapImage a) :
    Quic.HeapFree.ARM64.HasImage (a.b.child .heapFree) s.mem := by
  apply z.image _ _ (MemoryFrame.perm k.launched.frame)
  intro v hit
  have eq := k.launched.frame.outside _ (z.span.protectedData _ hit)
  exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))

theorem granted (z : HeapImage a) (pick : allocatedBlock h off = some block) :
    Quic.HeapFree.ARM64.LoadedEntry (a.calls (heapSite os.profile)) (k.child e h) := by
  have g := e.geometry
  have span := z.span
  have base := heapTarget e.located
  have lease := span.leases g e.incoming.1 e.located e.link
  have size : StreamFree.Registered.heapText os.profile = Quic.HeapFree.ARM64.image.length := by cases os <;> rfl
  have stack : os.profile.stack = 0 := by cases os <;> rfl
  rw [size,stack] at lease
  have frame := k.launched.frame
  have full : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) :=
    (frame.text e).linked
  have linked := e.located.heapLinked e.link e.incoming.1 g full
  have pc := k.launched.pc
  have link := k.launched.link
  rw [resume_eq e] at link
  refine ⟨pc.trans base.symm,k.launched.live,?_,?_,?_,k.valid e pick,?_,?_,?_⟩
  · rw [base];exact k.image z
  · rw [k.args e];exact linked
  · rw [k.args e];exact lease
  · change s.sp.toNat % 16 = 0
    rw [k.launched.sp];exact g.nested_aligned.trans stack
  · rw [k.args e]
    intro v w hit
    apply frame.read e
    rcases hit with state|arg
    · exact .inl state
    · exact .inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (subinside g.releaseCell arg))))
  · rw [k.args e]
    exact fun v w hit => frame.write e _ _ (.inl hit)

end AtHeap

end Quic.StreamTell.ARM64
