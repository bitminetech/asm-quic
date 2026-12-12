import Reference.QuicAssignIDs

namespace Quic.AssignIDs

/-! State layout pinned to asm-quic 1935593376bb023d056ca1f9735456358a419fb2,
`include/state.inc` and `quic_layout`. Offsets and counts are LE u64. -/

def layoutVersion : Nat := 1
def headerSize : Nat := 1480
def extentOffset : Nat := 0
def versionOffset : Nat := 8
def connectionTableOffset : Nat := 912
def connectionCountOffset : Nat := 920
def streamTableOffset : Nat := 928
def streamCountOffset : Nat := 936
def heapOffset : Nat := 944

def connectionSize : Nat := 2520
def streamSize : Nat := 352
def roleOffset : Nat := 16
def peerLimitOffset : Nat := 2080
def openedOffset : Nat := 2152
def headOffset : Nat := 2184
def nextOffset : Nat := 24
def idOffset : Nat := 32

def noSlot : Word := -1
def noID : Word := -1
def status : Word := 0

def workBound (slots : Nat) : Nat :=
  16 + (slots + 1) * (12 * slots + 20)

end Quic.AssignIDs
