import Expected.QuicFrameAckARM64SpaceImage
import Proofs.QuicFrameAckSpaceLink
import Proofs.QuicFrameAckARM64Launch

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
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

variable {slots temps : Slots} {k : SpaceID} {q : Input}

def spaceSlots (slots : List (Nat × Address)) (k : SpaceID) :=
  (spaceInOffset os.profile,k.value)::slots

structure AtSpace (a : Invocation os) (m : Bytes) (slots temps : Slots) (k : SpaceID) (s : Arm64.State) : Prop
    extends Launched a m (spaceSlots (os := os) slots k) temps k.call s where
  arg : Space.ARM64.inputPtr s = spaceIn os.profile a.b
  out : Space.ARM64.outputPtr s = spaceOut os.profile a.b

theorem enterSpace (e : Loaded l a) (h : Active a q s (callOffset k.call))
    (bank : Working os.profile a.b m (bytes s.mem) (spaceSlots (os := os) slots k) temps)
    (arg : Space.ARM64.inputPtr s = spaceIn os.profile a.b)
    (out : Space.ARM64.outputPtr s = spaceOut os.profile a.b) :
    let t := invoke a.b k.call s
    Path engine os.profile a.b [callEvent a.b k.call] s t ∧ AtSpace a m slots temps k t := by
  intro t
  have start := launch k.call e h bank
  exact ⟨start.1,start.2,arg,out⟩

theorem AtSpace.index (h : AtSpace a m slots temps k s) (e : Loaded l a) :
    Space.ARM64.input s = k.value := by
  have fit := subvalid e.geometry.scratch e.geometry.spaceInHit
  unfold Space.ARM64.input
  rw [h.arg]
  exact (Quic.TPWrite.ARM64.read_word _ _ fit).trans (h.bank.bank.value _ _ List.mem_cons_self)

theorem spaceTarget (k : SpaceID) (e : Loaded l a) :
    (a.calls (k.call.index os.profile)).actualEntry = a.b.child .space := by
  rw [← k.call.target e.located]
  cases k <;> rfl

end Quic.FrameAck.ARM64
