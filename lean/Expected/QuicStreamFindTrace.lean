import Expected.QuicStreamFindImages
import Reference.QuicStreamFind

namespace Quic.StreamFind

open Quic.Put24.Contract (Profile Event)

structure Visit where
  index : Word
  hit : Bool
  deriving DecidableEq

/-- The slots visited through the first hit, or the whole list on a miss. -/
def visits (id : Word) : List Slot → List Visit
  | [] => []
  | slot :: tail =>
      if slot.id = id then [⟨slot.index, true⟩]
      else ⟨slot.index, false⟩ :: visits id tail

def slotReads (base table : Word) (visit : Visit) : List Event :=
  let slot := base + StreamAt.result table visit.index
  ⟨.read, slot + 32, 8⟩ :: if visit.hit then [] else [⟨.read, slot + 24, 8⟩]

def scanWords (state table id : Word) : List Slot → List (Word × Nat)
  | [] => []
  | slot :: tail =>
    let base := state + StreamAt.result table slot.index
    (base + 32,8) :: if slot.id = id then [] else (base + 24,8) :: scanWords state table id tail

def perSlotPCs (profile : Profile) (hit : Bool) : List Nat :=
  let (common, next) := match profile with
    | .linuxX86 | .windowsX86 | .macosX86 => ([13,17,19,26,29,33,37], [39,43])
    | .linuxArm | .windowsArm | .macosArm => ([16,20,24,28,32,36,40], [44,48])
    | .linuxRV => ([16,20,24,26,30,34], [38,42])
  common ++ if hit then [] else next

def entryPCs : Profile → List Nat
  | .linuxX86 | .windowsX86 | .macosX86 => [0,7,10]
  | .linuxArm | .windowsArm | .macosArm => [0,4,8,12]
  | .linuxRV => [0,4,8,10,14]

def sentinelPCs : Profile → List Nat
  | .linuxX86 | .windowsX86 | .macosX86 => [13,17]
  | .linuxArm | .windowsArm | .macosArm => [16,20]
  | .linuxRV => [16]

def returnPCs : Profile → List Nat
  | .linuxX86 | .windowsX86 | .macosX86 => [45,48,50]
  | .linuxArm | .windowsArm | .macosArm => [52,56,60]
  | .linuxRV => [44,48,50]

/-- Instruction offsets for the loop's reference path on each sealed image. -/
def pathPCs (profile : Profile) (id : Word) (slots : List Slot) : List Nat :=
  entryPCs profile ++ (visits id slots).flatMap (fun visit => perSlotPCs profile visit.hit) ++
    (if (first id slots).isNone then sentinelPCs profile else []) ++ returnPCs profile

def instructions (p : Profile) : List (Nat × Nat) :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [(0,7),(7,3),(10,3),(13,4),(17,2),(19,7),(26,3),(29,4),(33,4),
     (37,2),(39,4),(43,2),(45,3),(48,2),(50,1)]
  | .linuxArm | .windowsArm | .macosArm =>
    (List.range 16).map fun i => (4 * i, 4)
  | .linuxRV =>
    [(0,4),(4,4),(8,2),(10,4),(14,2),(16,4),(20,4),(24,2),(26,4),
     (30,4),(34,4),(38,4),(42,2),(44,4),(48,2),(50,2)]

structure BufferAddresses where
  state : Word
  head : Word
  query : Word
  output : Word
  stack : Word

def expectedReads (k : BufferAddresses) (profile : Profile)
    (table id : Word) (slots : List Slot) : List (Word × Nat) :=
  [(k.state + 928,8),(k.head,8),(k.query,8)] ++ scanWords k.state table id slots ++
    if profile.stack = 8 then [(k.stack,8)] else []

end Quic.StreamFind
