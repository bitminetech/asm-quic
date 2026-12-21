import Expected.QuicFramesOutLength
import Proofs.QuicFramesOutCryptoMin
import Proofs.QuicFramesOutPendingGeometry
import Proofs.QuicFramesOutBinding
import Proofs.QuicFramesOutBranch

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile Public)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamFree.Registered (subvalid submem subinside wordAt)

abbrev lengthValue := sendWord

theorem lengthBound (b : Buffers) (q : State) : (lengthValue b q).toNat < 16384 := by
  have := amountBound (readRequest b (fun _ => 0)) q
  rw [sendCountEq] at this
  rw [lengthValue,sendWord,BitVec.toNat_ofNat]
  omega

def lengthBytes (b : Buffers) (q : State) :=
  Vput2.encode (UInt64.ofBitVec (lengthValue b q)) (lengthBound b q)

theorem lengthBytes_eq (b : Buffers) (q : State) :
    lengthBytes b q = [UInt8.ofNat (64 + sendCount b q / 256),UInt8.ofNat (sendCount b q)] := by
  have bound := amountBound (readRequest b (fun _ => 0)) q
  rw [sendCountEq] at bound
  have n : (UInt64.ofBitVec (lengthValue b q)).toNat = sendCount b q := by
    change (lengthValue b q).toNat = _
    rw [lengthValue,sendWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [lengthBytes,Vput2.encode_bytes,n]

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

def lengthCall : Profile → Nat
  | .linuxRV => 642
  | .linuxArm | .windowsArm | .macosArm => 768
  | _ => 840

def lengthWindow : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 8
  | _ => 6

theorem lengthTarget (placed : Located l calls b) :
    (calls (lengthSite p)).actualEntry = b.child .length :=
  (Call.cryptoLength.target placed).symm

theorem lengthPresent (p : Profile) : used p .length := Call.cryptoLength.present p

theorem lengthPosition (bound : Bound l calls b) :
    (calls (lengthSite p)).actualCall = b.entry + BitVec.ofNat 64 (lengthCall p) := by
  have distance : (callSite (lengthSite p)).edge.site =
      (linkMap p).entry + BitVec.ofNat 64 (lengthCall p) := by cases p <;> decide +kernel
  rw [(calls _).callIdentity,(bound.links _).2.1,(bound.links _).2.2,bound.base,l.entryIdentity,
    bound.entry,distance,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm l.slide]

variable (g : Geometry p b)
include g

theorem lengthSpan (bound : Bound l calls b) :
    inside (b.code p) (calls (lengthSite p)).actualCall (lengthWindow p) := by
  rw [lengthPosition bound]
  exact inside_offset g.code (by change lengthCall p + lengthWindow p ≤ (fetchImage p).length
                                 cases p <;> decide +kernel) (by cases p <;> decide)

theorem lengthNext (bound : Bound l calls b) :
    let ret := continuation (calls (lengthSite p))
    inside (b.code p) ret (lengthWindow p - p.callLength) ∧
      ret.toNat = b.entry.toNat + (lengthCall p + p.callLength) := by
  have fit : lengthCall p + p.callLength + (lengthWindow p - p.callLength) ≤ (fetchImage p).length :=
    by cases p <;> decide +kernel
  have pos : 0 < lengthWindow p - p.callLength := by cases p <;> decide
  dsimp only [continuation]
  rw [lengthPosition bound,BitVec.add_assoc,← BitVec.ofNat_add]
  exact ⟨inside_offset g.code fit pos,offset_nat g.code fit pos⟩

theorem lengthInput : (Region.mk (scratchAt p b 0) 8).Valid :=
  subvalid g.scratch (g.sharedWord (by decide))

theorem lengthOutput : inside (b.scratch p) (scratchAt p b 8) 8 := g.sharedWord (by decide)

theorem lengthValid : (Region.mk (scratchAt p b 8) 8).Valid := subvalid g.scratch (lengthOutput g)

theorem lengthApart : (Region.mk (scratchAt p b 0) 8).Disjoint ⟨scratchAt p b 8,8⟩ :=
  fun v l r => g.sharedApart (i := 8) (j := 0) (by decide) (by decide) (by decide) v r l

theorem lengthReturn : (Region.mk (childSP p b) p.stack).Disjoint ⟨scratchAt p b 8,8⟩ :=
  fun v l r => g.sharedBelow (i := 8) (by decide) v r l

theorem lengthAway (sep : (b.stack p).Disjoint (lengthCode p b)) :
    (lengthCode p b).Disjoint ⟨scratchAt p b 8,8⟩ :=
  fun v text hit => sep v (submem (Geometry.scratchStack p b) (submem (lengthOutput g) hit)) text

end Quic.FramesOut.Registered
