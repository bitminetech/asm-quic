import Expected.QuicRecvPNLinked

namespace Quic.RecvPN.Linked

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

def readLE (data : List UInt8) (off n : Nat) : Nat :=
  ((List.range n).map (fun i => data[off+i]!.toNat * 256 ^ i)).sum

def x86Displacement (data : List UInt8) (off : Nat) : BitVec 64 :=
  (BitVec.ofNat 32 (readLE data (off+1) 4)).signExtend 64 + 5

def armDisplacement (data : List UInt8) (off : Nat) : BitVec 64 :=
  ((BitVec.ofNat 26 (readLE data off 4)).signExtend 64) <<< 2

def rvDisplacement (data : List UInt8) (off : Nat) : BitVec 64 :=
  let w := readLE data off 4
  let signed := w / 2^31 * 2^20 + (w / 2^12 % 2^8) * 2^12 +
    (w / 2^20 % 2) * 2^11 + (w / 2^21 % 2^10) * 2
  (BitVec.ofNat 21 signed).signExtend 64

def BranchEncoding (profile : Profile) (data : List UInt8) (off : Nat) : Prop :=
  match profile with
  | .linuxX86 | .windowsX86 | .macosX86 => data[off]! = 0xe8
  | .linuxArm | .windowsArm | .macosArm => readLE data off 4 / 2^26 = 0x25
  | .linuxRV => readLE data off 4 % 4096 = 0xef

instance (p : Profile) (data : List UInt8) (off : Nat) : Decidable (BranchEncoding p data off) :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 => inferInstanceAs (Decidable (data[off]! = 0xe8))
  | .linuxArm | .windowsArm | .macosArm => inferInstanceAs (Decidable (readLE data off 4 / 2^26 = 0x25))
  | .linuxRV => inferInstanceAs (Decidable (readLE data off 4 % 4096 = 0xef))

def displacement (p : Profile) : List UInt8 → Nat → BitVec 64 :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 => x86Displacement
  | .linuxArm | .windowsArm | .macosArm => armDisplacement
  | .linuxRV => rvDisplacement

def insertOffset (p : Profile) : Nat := ((binding p).insertCall - (binding p).entry).toNat
def removeOffset (p : Profile) : Nat := ((binding p).removeCall - (binding p).entry).toNat

theorem directCallEncoding (p : Profile) :
    BranchEncoding p (callerCode p) (binding p).callerPrefix ∧
    BranchEncoding p (recvCode p).bytes (insertOffset p) ∧
    BranchEncoding p (recvCode p).bytes (removeOffset p) := by
  cases p <;> decide +kernel

theorem staticTarget (p : Profile) :
    (binding p).callerCall + displacement p (callerCode p) (binding p).callerPrefix = (binding p).entry ∧
    (binding p).insertCall + displacement p (recvCode p).bytes (insertOffset p) = (binding p).insertEntry ∧
    (binding p).removeCall + displacement p (recvCode p).bytes (removeOffset p) = (binding p).removeEntry := by
  cases p <;> decide +kernel

theorem insertCallAt {p : Profile} (l : Load p) (h : identity l) :
    insertCall l = addr l.actualEntry (insertOffset p) := by
  rw [insertCall, addr, l.entryIdentity, h.1]
  have decoded : BitVec.ofNat 64 (insertOffset p) = (binding p).insertCall - (binding p).entry := by
    cases p <;> decide +kernel
  rw [decoded]
  bv_omega

theorem removeCallAt {p : Profile} (l : Load p) (h : identity l) :
    removeCall l = addr l.actualEntry (removeOffset p) := by
  rw [removeCall, addr, l.entryIdentity, h.1]
  have decoded : BitVec.ofNat 64 (removeOffset p) = (binding p).removeCall - (binding p).entry := by
    cases p <;> decide +kernel
  rw [decoded]
  bv_omega

theorem loadedTarget {p : Profile} (l : Load p) (h : identity l) :
    l.actualCall + displacement p (callerCode p) (binding p).callerPrefix = l.actualEntry ∧
    insertCall l + displacement p (recvCode p).bytes (insertOffset p) = insertEntry l ∧
    removeCall l + displacement p (recvCode p).bytes (removeOffset p) = removeEntry l := by
  obtain ⟨caller, insert, remove⟩ := staticTarget p
  constructor
  · rw [l.callIdentity, l.entryIdentity, h.1, h.2]
    exact (show _ = ((binding p).callerCall + displacement p (callerCode p) (binding p).callerPrefix) + l.slide by bv_omega).trans
      (congrArg (· + l.slide) caller)
  · unfold insertCall removeCall insertEntry removeEntry
    constructor
    · exact (show _ = ((binding p).insertCall + displacement p (recvCode p).bytes (insertOffset p)) + l.slide by bv_omega).trans
        (congrArg (· + l.slide) insert)
    · exact (show _ = ((binding p).removeCall + displacement p (recvCode p).bytes (removeOffset p)) + l.slide by bv_omega).trans
        (congrArg (· + l.slide) remove)

end Quic.RecvPN.Linked
