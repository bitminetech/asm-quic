import Expected.QuicFramesOutRISCV64SpaceImage
import Proofs.QuicFramesOutSpaceLink
import Proofs.QuicFramesOutRISCV64Launch
import Proofs.QuicFramesOutRISCV64SpaceSetup

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {k : Later} {n : Nat}

def spaceBegin : Later → Nat
  | .application => 390
  | .handshake => 424

def spacePrep (b : Buffers) (p : Profile) : Later → List Event
  | .application => space2SetupLog p b
  | .handshake => space1SetupLog p b

def spaceSlots (a : Invocation) (k : Later) :=
  (spaceInOffset .linuxRV,k.value)::dataSlots a

structure AtSpace (a : Invocation) (m : Bytes) (k : Later) (s : RAMMachine) : Prop
    extends Launched a m (spaceSlots a k) k.call s where
  arg : HasWord s 10 (spaceIn .linuxRV a.b)
  out : HasWord s 11 (spaceOut .linuxRV a.b)

theorem prepareSpace (e : Loaded l a) (h : Active l a s (spaceBegin k) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a)) :
    ∃ t, Path engine .linuxRV a.b (spacePrep a.b .linuxRV k) s t ∧
      Active l a t (callOffset k.call) n ∧
      Installed .linuxRV a.b m (bytes a t) (spaceSlots a k) ∧
      HasWord t 10 (spaceIn .linuxRV a.b) ∧
      HasWord t 11 (spaceOut .linuxRV a.b) := by
  cases k
  all_goals first | exact space2Setup e h bank | exact space1Setup e h bank

theorem enterSpace (e : Loaded l a) (z : SpaceImage a) (h : Active l a s (callOffset k.call) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (spaceSlots a k))
    (arg : HasWord s 10 (spaceIn .linuxRV a.b))
    (out : HasWord s 11 (spaceOut .linuxRV a.b)) :
    let t := callStep l.actualEntry (callOffset k.call) (a.b.child k.call.kind) s
    Path engine .linuxRV a.b [callEvent a.b k.call] s t ∧ AtSpace a m k t := by
  intro t
  have can : (a.b.child k.call.kind).toNat % 4 = 0 := by
    rw [show k.call.kind = .space by cases k <;> rfl]
    exact z.aligned
  have start := launch k.call e h bank can
  exact ⟨start.1,start.2,arg.callKeep (by decide),out.callKeep (by decide)⟩

theorem AtSpace.index (h : AtSpace a m k s) (e : Loaded l a) :
    mappedBytes (mapping a s) (spaceIn .linuxRV a.b) 8 = k.value := by
  have fit := subvalid e.geometry.scratch e.geometry.spaceInHit
  exact (mappedWord fit rfl).trans (h.bank.value _ _ List.mem_cons_self)

theorem spaceTarget (k : Later) (e : Loaded l a) :
    (a.calls (k.call.index .linuxRV)).actualEntry = a.b.child .space := by
  rw [← k.call.target e.located]
  cases k <;> rfl

end Quic.FramesOut.RISCV64
