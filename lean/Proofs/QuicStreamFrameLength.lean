import Expected.QuicStreamFrameLength
import Proofs.QuicStreamFrameRoom

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile Public)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamFree.Registered (subvalid submem subinside wordAt)

def lengthValue (q : Request) (fit : representable q) := BitVec.ofNat 64 (plan q fit).count

theorem lengthBound (q : Request) (fit : representable q) :
    (lengthValue q fit).toNat < 16384 := by
  have := (plan q fit).short
  rw [lengthValue,BitVec.toNat_ofNat]
  omega

def lengthBytes (q : Request) (fit : representable q) :=
  Vput2.encode (UInt64.ofBitVec (lengthValue q fit)) (lengthBound q fit)

theorem lengthBytes_eq (q : Request) (fit : representable q) :
    lengthBytes q fit = [UInt8.ofNat (64 + (plan q fit).count / 256),UInt8.ofNat (plan q fit).count] := by
  have bound := (plan q fit).short
  have n : (UInt64.ofBitVec (lengthValue q fit)).toNat = (plan q fit).count := by
    change (lengthValue q fit).toNat = _
    rw [lengthValue,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [lengthBytes,Vput2.encode_bytes,n]

theorem streamHeader (q : Request) (fit : representable q) :
    header q fit (plan q fit) =
      [(if (plan q fit).fin then 15 else 14)] ++ Field.streamID.encoded q fit ++
      Field.streamOffset.encoded q fit ++ lengthBytes q fit := rfl

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

def lengthCall : Profile → Nat
  | .linuxRV => 202
  | .linuxArm | .windowsArm | .macosArm => 264
  | _ => 277

def lengthWindow : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 8
  | _ => 6

theorem lengthTarget (placed : Located l calls b) :
    (calls (lengthSite p)).actualEntry = b.child .length :=
  (Call.dataSize.target placed).symm

theorem lengthPresent (p : Profile) : used p .length := Call.dataSize.present p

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

theorem localNat {d n : Nat} (fit : d+n ≤ 128) (pos : 0 < n) :
    (localPtr p b d).toNat = (b.fp p).toNat + (bodyStart p+d) :=
  offset_nat g.frameValid (w := n) (by
    change bodyStart p+d+n ≤ frame p
    cases p <;> simp only [bodyStart,frame] <;> omega) pos

theorem lengthInput : (Region.mk (localPtr p b 40) 8).Valid :=
  subvalid g.stack (g.localInside (off := 40) (by decide) (by decide))

theorem lengthOutput : inside (b.scratch p) (localPtr p b 48) 8 :=
  g.frameWord (off := bodyStart p+48) (by cases p <;> decide) (by decide)

theorem lengthValid : (Region.mk (localPtr p b 48) 8).Valid := subvalid g.scratch (lengthOutput g)

theorem lengthApart : (Region.mk (localPtr p b 40) 8).Disjoint ⟨localPtr p b 48,8⟩ := by
  intro v one two
  simp only [Region.Contains] at one two
  simp only [localNat g (d := 40) (n := 8) (by decide) (by decide),
    localNat g (d := 48) (n := 8) (by decide) (by decide)] at one two
  omega

theorem lengthReturn : (Region.mk (childSP p b) p.stack).Disjoint ⟨localPtr p b 48,8⟩ := by
  intro v one two
  simp only [Region.Contains] at one two
  simp only [childSP,g.nested_sp,localNat g (d := 48) (n := 8) (by decide) (by decide)] at one two
  have := g.fp_nat
  have := g.below
  unfold writable depth at *
  omega

theorem lengthAway (sep : (b.stack p).Disjoint (lengthCode p b)) :
    (lengthCode p b).Disjoint ⟨localPtr p b 48,8⟩ :=
  fun v text hit => sep v (submem (g.localInside (off := 48) (n := 8) (by decide) (by decide)) hit) text

end Quic.StreamFrame.Registered
