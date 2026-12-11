import EthLib.Base.ByteOrder

namespace Quic.ConnNew

def buddyHeaderBytes : Nat := 16
def sentRecordBytes : Nat := 128
def historyDescriptorBytes : Nat := 24

def recordCapacity (blockBytes : Nat) : Nat :=
  (blockBytes - buddyHeaderBytes) / sentRecordBytes

def descriptorOffset (blockBytes : Nat) : Nat :=
  buddyHeaderBytes + sentRecordBytes * recordCapacity blockBytes

abbrev ByteMemory := Nat → UInt8

def storeZeroWord (memory : ByteMemory) (base : Nat) : ByteMemory :=
  fun address =>
    if inside : base ≤ address ∧ address < base + 8 then
      (EthLib.Base.ByteOrder.toLE 8 0)[address - base]'(by omega)
    else memory address

/-- Initialization at the successful sent-ring allocation edge. -/
def initializeHistory (memory : ByteMemory) (blockBase blockBytes : Nat) : ByteMemory :=
  let base := blockBase + descriptorOffset blockBytes
  storeZeroWord (storeZeroWord (storeZeroWord memory base) (base + 8)) (base + 16)

end Quic.ConnNew
