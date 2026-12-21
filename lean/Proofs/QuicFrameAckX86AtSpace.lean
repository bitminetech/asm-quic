import Expected.QuicFrameAckX86SpaceImage
import Proofs.QuicFrameAckSpaceLink
import Proofs.QuicFrameAckX86Launch

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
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

variable {slots temps : Slots} {k : SpaceID} {q : Input}

def spaceSlots (slots : List (Nat × Address)) (k : SpaceID) :=
  (spaceInOffset os.profile,k.value)::slots

structure AtSpace (a : Invocation os) (m : Bytes) (slots temps : Slots) (k : SpaceID) (s : Cpu) : Prop
    extends Launched a m (spaceSlots (os := os) slots k) temps k.call s where
  arg : s.regs.rdi = spaceIn os.profile a.b
  out : s.regs.rsi = spaceOut os.profile a.b

theorem enterSpace (e : Loaded l a) (z : SpaceImage a) (h : Active a q s (callOffset k.call))
    (bank : Working os.profile a.b m (bytes s.mem) (spaceSlots (os := os) slots k) temps)
    (arg : s.regs.rdi = spaceIn os.profile a.b)
    (out : s.regs.rsi = spaceOut os.profile a.b) :
    let t := invoke a.b k.call s
    Path engine os.profile a.b [callEvent os.profile a.b k.call] s t ∧ AtSpace a m slots temps k t := by
  intro t
  have can : canonical (a.b.child k.call.kind) = true := by
    rw [show k.call.kind = .space by cases k <;> rfl]
    exact (z.executable _ (by simp [spaceText,Region.Contains])).2
  have start := launch k.call e h bank can
  exact ⟨start.1,start.2,arg,out⟩

theorem AtSpace.index (h : AtSpace a m slots temps k s) (e : Loaded l a) :
    Space.X86_64.input s = k.value := by
  have fit := subvalid e.geometry.scratch e.geometry.spaceInHit
  unfold Space.X86_64.input
  rw [h.arg]
  exact (Quic.TPWrite.X86_64.read_word _ _ fit).trans (h.bank.bank.value _ _ List.mem_cons_self)

theorem spaceTarget (k : SpaceID) (e : Loaded l a) :
    (a.calls (k.call.index os.profile)).actualEntry = a.b.child .space := by
  rw [← k.call.target e.located]
  cases k <;> rfl

end Quic.FrameAck.X86_64
