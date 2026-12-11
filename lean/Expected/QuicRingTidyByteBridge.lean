import Expected.QuicRingTidyContract

namespace Quic.RingTidy

abbrev Address := BitVec 64
abbrev MachineBytes := Address → BitVec 8

def extractBytes (read : MachineBytes) : ByteMemory :=
  fun a => UInt8.ofBitVec (read (BitVec.ofNat 64 a))

def wordBytes (byte : Nat → BitVec 8) : Address :=
  byte 7 ++ byte 6 ++ byte 5 ++ byte 4 ++ byte 3 ++ byte 2 ++ byte 1 ++ byte 0

def machineWord (read : MachineBytes) (address : Address) : Address :=
  wordBytes (fun i => read (address + BitVec.ofNat 64 i))

def machineStore (read : MachineBytes) (address value : Address) (a : Address) : BitVec 8 :=
  if (a - address).toNat < 8 then (value >>> (8 * (a - address).toNat)).setWidth 8
  else read a

def projectedWords (read : MachineBytes) (address : Nat) : Prop :=
  address + 8 ≤ 2^64 →
    (machineWord read (BitVec.ofNat 64 address)).toNat = loadWord (extractBytes read) address

def projectedStore (read : MachineBytes) (address : Nat) (value : Address) : Prop :=
  address + 8 ≤ 2^64 →
    ∀ a, a < 2^64 →
      extractBytes (machineStore read (BitVec.ofNat 64 address) value) a =
        storeWord (extractBytes read) address value.toNat a

def machineLive (read : MachineBytes) (records : Address) (i : Nat) : Bool :=
  (machineWord read (records + (BitVec.ofNat 64 i <<< 7) + 16)).getLsbD 24

def machineAfter (read : MachineBytes) (metadata records : Address) : MachineBytes :=
  let capacity := (machineWord read metadata).toNat
  let head := (machineWord read (metadata + 8)).toNat
  let count := (machineWord read (metadata + 16)).toNat
  let live := machineLive read records
  machineStore (machineStore read (metadata + 8)
    (BitVec.ofNat 64 (nextHead live capacity head count)))
    (metadata + 16) (BitVec.ofNat 64 (nextCount live capacity head count))

def PortableBridgeExpected : Prop :=
  ∀ (read : MachineBytes) (metadata records : Address) (metaExtent recordExtent : Nat),
    let bytes := extractBytes read
    Layout metadata.toNat records.toNat metaExtent recordExtent
      (loadWord bytes metadata.toNat) (loadWord bytes (metadata.toNat + 8))
      (loadWord bytes (metadata.toNat + 16)) →
    ∀ a, a < 2^64 →
      extractBytes (machineAfter read metadata records) a =
        memoryAfter bytes metadata.toNat records.toNat a

end Quic.RingTidy
