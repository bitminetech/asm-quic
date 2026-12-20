import Expected.QuicFramesOutX86SpaceImage
import Proofs.QuicFramesOutSpaceLink
import Proofs.QuicFramesOutX86Launch
import Proofs.QuicFramesOutX86SpaceSetup

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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

variable {k : Later} {n : Nat}

def spaceBegin : Later → Nat
  | .application => 467
  | .handshake => 532

def spacePrep (b : Buffers) (p : Profile) : Later → List Event
  | .application => space2SetupLog p b
  | .handshake => space1SetupLog p b

def spaceSlots (a : Invocation os) (k : Later) :=
  (spaceInOffset os.profile,k.value)::dataSlots a

structure AtSpace (a : Invocation os) (m : Bytes) (k : Later) (s : Cpu) : Prop
    extends Launched a m (spaceSlots a k) k.call s where
  arg : s.regs.rdi = spaceIn os.profile a.b
  out : s.regs.rsi = spaceOut os.profile a.b

theorem prepareSpace (e : Loaded l a) (h : Active a s (spaceBegin k) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (spacePrep a.b os.profile k) s t ∧
      Active a t (callOffset k.call) n ∧
      Installed os.profile a.b m (bytes t.mem) (spaceSlots a k) ∧
      t.regs.rdi = spaceIn os.profile a.b ∧
      t.regs.rsi = spaceOut os.profile a.b := by
  cases k <;> cases os
  all_goals first | exact space2Setup e h bank | exact space1Setup e h bank

theorem enterSpace (e : Loaded l a) (z : SpaceImage a) (h : Active a s (callOffset k.call) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (spaceSlots a k))
    (arg : s.regs.rdi = spaceIn os.profile a.b)
    (out : s.regs.rsi = spaceOut os.profile a.b) :
    let t := invoke a.b k.call s
    Path engine os.profile a.b [callEvent os.profile a.b k.call] s t ∧ AtSpace a m k t := by
  intro t
  have can : canonical (a.b.child k.call.kind) = true := by
    rw [show k.call.kind = .space by cases k <;> rfl]
    exact (z.executable _ (by simp [spaceText,Region.Contains])).2
  have start := launch k.call e h bank can
  exact ⟨start.1,start.2,arg,out⟩

theorem AtSpace.index (h : AtSpace a m k s) (e : Loaded l a) :
    Space.X86_64.input s = k.value := by
  have fit := subvalid e.geometry.scratch e.geometry.spaceInHit
  unfold Space.X86_64.input
  rw [h.arg]
  exact (Quic.TPWrite.X86_64.read_word _ _ fit).trans (h.bank.value _ _ List.mem_cons_self)

theorem spaceTarget (k : Later) (e : Loaded l a) :
    (a.calls (k.call.index os.profile)).actualEntry = a.b.child .space := by
  rw [← k.call.target e.located]
  cases k <;> rfl

end Quic.FramesOut.X86_64
