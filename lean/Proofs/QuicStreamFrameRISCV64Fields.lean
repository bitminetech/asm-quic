import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Feed

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {fit : representable a.b.q} {j : Field}

def oneFieldLog (b : Buffers) (fit : representable b.q) (j : Field) :=
  feedLog b j ++ copyLog b fit j 0 (j.encoded b.q fit).length

theorem writeField (e : Loaded l a) (w : Writing l a fit s (feedPC j) (beforeField a.b.q fit j)) :
    ∃ t, Path engine .linuxRV a.b (oneFieldLog a.b fit j) s t ∧
      Writing l a fit t (nextPC j) (beforeField a.b.q fit j ++ j.encoded a.b.q fit) := by
  obtain ⟨u,setup,ready⟩ := beginField e w
  obtain ⟨t,path,final⟩ := copyField e ready
  exact ⟨t,setup.append path,final⟩

theorem oneFieldScope (e : Loaded l a) (reach : reachesReader a.b.q fit) (j : Field) :
    Scoped .linuxRV a.b (oneFieldLog a.b fit j) :=
  (feedScope e j).append (copyScope e reach (Nat.zero_add _))

theorem oneFieldCost (b : Buffers) (fit : representable b.q) (j : Field) :
    (oneFieldLog b fit j).length ≤ 50 := by
  have feed : (feedLog b j).length = 2 := rfl
  have := j.small b.q fit
  rw [oneFieldLog,List.length_append,feed,copyCost]
  omega

def fieldsLog (b : Buffers) (fit : representable b.q) :=
  tagLog b ++ oneFieldLog b fit .streamID ++ oneFieldLog b fit .streamOffset

theorem fieldsCost (b : Buffers) (fit : representable b.q) :
    (fieldsLog b fit).length ≤ 106 := by
  have tag : (tagLog b).length = 6 := rfl
  have := oneFieldCost b fit .streamID
  have := oneFieldCost b fit .streamOffset
  rw [fieldsLog,List.length_append,List.length_append,tag]
  omega

theorem fieldsScope (e : Loaded l a) (reach : reachesReader a.b.q fit) :
    Scoped .linuxRV a.b (fieldsLog a.b fit) :=
  ((tagScope e reach).append (oneFieldScope e reach .streamID)).append
    (oneFieldScope e reach .streamOffset)

theorem writeFields (e : Loaded l a) (res : CheckedReader l a fit s 0) (reach : reachesReader a.b.q fit) :
    ∃ t, Path engine .linuxRV a.b (fieldsLog a.b fit) s t ∧
      Writing l a fit t 294 (beforePair a.b.q fit) := by
  obtain ⟨u,first,tagged⟩ := writeTag e res reach
  obtain ⟨v,id,mid⟩ := writeField (j := .streamID) e tagged
  obtain ⟨t,off,done⟩ := writeField (j := .streamOffset) e mid
  exact ⟨t,(first.append id).append off,done⟩

end Quic.StreamFrame.RISCV64
