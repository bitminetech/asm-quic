import Expected.QuicOnAckRISCV64SpaceImage
import Proofs.QuicOnAckSpaceLink
import Proofs.QuicOnAckRISCV64Launch

noncomputable section
namespace Quic.OnAck.RISCV64
variable {prior : Quic.RISCV64.LinuxRAM.RAMMachine}
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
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

variable {slots : List (Nat × Address)} {k : SpaceID} {q : Request}

def spaceSlots (slots : List (Nat × Address)) (k : SpaceID) :=
  (spaceInOffset .linuxRV,k.value)::slots

structure AtSpace (a : Invocation) (m : Bytes) (slots : List (Nat × Address)) (k : SpaceID) (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop
    extends Launched (origin := origin) a m (spaceSlots slots k) k.call s where
  arg : HasWord s 10 (spaceIn .linuxRV a.b)
  out : HasWord s 11 (spaceOut .linuxRV a.b)

theorem enterSpace (e : Loaded l a) (z : SpaceImage a) (h : Active (origin := prior) l a q s (callOffset k.call))
    (bank : Installed .linuxRV a.b m (bytes a s) (spaceSlots slots k))
    (arg : HasWord s 10 (spaceIn .linuxRV a.b))
    (out : HasWord s 11 (spaceOut .linuxRV a.b)) :
    let t := callStep l.actualEntry (callOffset k.call) (a.b.child k.call.kind) s
    Path engine .linuxRV a.b [callEvent a.b k.call] s t ∧ AtSpace (origin := prior) a m slots k t := by
  intro t
  have can : (a.b.child k.call.kind).toNat % 4 = 0 := by
    rw [show k.call.kind = .space by cases k <;> rfl]
    exact z.aligned
  have start := launch k.call e h bank can
  exact ⟨start.1,start.2,arg.callKeep (by decide),out.callKeep (by decide)⟩

theorem AtSpace.index (h : AtSpace (origin := prior) a m slots k s) (e : Loaded l a) :
    mappedBytes (mapping a s) (spaceIn .linuxRV a.b) 8 = k.value := by
  have fit := subvalid e.geometry.scratch e.geometry.spaceInHit
  exact (mappedWord fit rfl).trans (h.bank.value _ _ List.mem_cons_self)

theorem spaceTarget (k : SpaceID) (e : Loaded l a) :
    (a.calls (k.call.index .linuxRV)).actualEntry = a.b.child .space := by
  rw [← k.call.target e.located]
  cases k <;> rfl

end Quic.OnAck.RISCV64
