import Proofs.QuicPacketBuildFrameMemory
import Proofs.QuicStreamOutIndexAccess

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written submem subvalid)
open Quic.StreamRead (address)
open Quic.AppFrames.Registered (Slot SlotWords Views)

variable {p : Profile} {b : Buffers} {m t : Bytes} {prior now : Word}
    {slots : List (Nat × Address)} {xs : List UInt8} {gap n : Nat}
    {r : Address} {targets : FrameTargets} {header payload : Nat → Prop}

open Quic.AppFrames.Registered (byteView echoLoad)
open Quic.StreamOut.Registered (regionByte)

theorem packetWriteByte (g : Geometry p b) (i : Nat) (hi : i < 160)
    (d : Nat) (fit : d+8 ≤ 160) (v w : Address) (pos : v = b.packet+BitVec.ofNat 64 d)
    (m : Bytes) :
    packetAt b (byteView (written m v w)) i =
      if d ≤ i ∧ i < d+8 then AddRef.littleEndianByte w (i-d) else packetAt b (byteView m) i := by
  subst v
  split
  · next hit =>
    have eq : address b.packet i = address (b.packet+BitVec.ofNat 64 d) (i-d) := by
      rw [address,address,BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_sub_of_le hit.1]
    rw [packetAt,eq,byteView,echoLoad (subvalid g.record (g.packetWord fit)) (wordWritten _ _ _) _ (by omega)]
  · next miss =>
    have loc : (address b.packet i).toNat = b.packet.toNat+i :=
      offset_nat g.record (d := i) (w := 1) hi (by decide)
    have addr := packetNat g d fit
    simp only [packetAt,byteView,written,Quic.HeapAlloc.Write.apply,loc,addr]
    split
    · omega
    · rfl

theorem clearedByte (g : Geometry p b) (i : Nat) (hi : i < 160) (m : Bytes) :
    packetAt b (byteView (cleared b m)) i = 0 := by
  have hit : b.packet.toNat ≤ (address b.packet i).toNat ∧
      (address b.packet i).toNat < b.packet.toNat+160 := regionByte g.record hi
  simp only [packetAt,byteView,cleared,hit]
  rfl

theorem numberedByte (g : Geometry p b) (m : Bytes) (i : Nat) (hi : i < 160) :
    packetAt b (byteView (numbered b m)) i =
      if i < 8 then word b.start i
      else if 24 ≤ i ∧ i < 32 then AddRef.littleEndianByte b.number.toBitVec (i-24)
      else if 32 ≤ i ∧ i < 40 then word b.space (i-32)
      else 0 := by
  rw [numbered,packetWriteByte g i hi 24 (by decide) (b.packet+24) _ rfl,identified,
    packetWriteByte g i hi 32 (by decide) (b.packet+32) _ rfl,packetWriteByte g i hi 0 (by decide) b.packet _ (by simp),
    clearedByte g i hi]
  simp only [Nat.zero_le,true_and,Nat.sub_zero]
  simp only [word] <;> grind

def readRequest (b : Buffers) (m : Bytes) := request b (wordAt m) (byteView m)
def answer (b : Buffers) (m : Bytes) := outcome b (wordAt m) (byteView m)

def completeHeader (b : Buffers) (xs : List UInt8) (gap : Nat) : Header := ⟨xs,gap,pnBytes b,true⟩

theorem completeSize (b : Buffers) (xs : List UInt8) (gap : Nat) :
    (completeHeader b xs gap).size = sizeWithPN xs gap := rfl

theorem zeroByte (i : Nat) : word 0 i = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp [word,AddRef.littleEndianByte,BitVec.toNat_ushiftRight]

theorem stampedByte (g : Geometry p b) (m : Bytes) (xs : List UInt8) (gap i : Nat) (hi : i < 160) :
    packetAt b (byteView (stamped b m xs gap)) i =
      packet (readRequest b m) (completeHeader b xs gap) i := by
  rw [stamped,packetWriteByte g i hi 8 (by decide) (b.packet+8) _ rfl,packet,completeSize]
  simp only [readRequest,request,frames,Header.lengthAt,completeHeader,withLength]
  by_cases eq : gap = 0
  · simp only [eq,if_true,numberedByte g m i hi,zeroByte]
    simp only [word] <;> grind
  · simp only [if_neg eq,packetWriteByte g i hi 56 (by decide) (b.packet+56) _ rfl,numberedByte g m i hi]
    simp only [word] <;> grind

theorem HeaderWritten.prepared (h : HeaderWritten p b m t slots xs gap) (g : Geometry p b)
    (i : Nat) (hi : i < 160) :
    packetAt b (byteView t) i = packet (readRequest b m) (completeHeader b xs gap) i :=
  (congrArg UInt8.toBitVec (h.record g _ (regionByte g.record hi))).trans (stampedByte g m xs gap i hi)

end Quic.PacketBuild.Registered
