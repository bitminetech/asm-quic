import Reference.QuicConnFindODCID

open Quic.ConnFindODCID EthLib.Base.ByteOrder

def prefixBytes (n : Nat) : Bytes 24 :=
  Vector.ofFn fun i => if i.val < n then UInt8.ofNat (i.val + 1) else 0

def cid (n : Nat) : ConnectionId :=
  ⟨toLE 8 n, prefixBytes n⟩

def peerAddress : Bytes 32 := Vector.ofFn fun i => UInt8.ofNat (3 * i.val)
def query (n : Nat) : Query := ⟨cid n, 19, peerAddress⟩
def slot (n : Nat) : Slot := ⟨1, 1, 1, 19, peerAddress, cid n⟩

def rejected : List Slot :=
  let s := slot 20
  [{ s with used := 0 }, { s with role := 0 }, { s with state := 5 },
   { s with socket := 20 }, { s with originalId := cid 19 },
   { s with address := Vector.replicate 32 0 }]

example : result 32 1480 (query 20) [] = (0, some 0) := by decide
example : result 32 1480 (query 20) rejected = (0, some 0) := by decide
example : result 32 1480 (query 20) (rejected ++ [slot 20, slot 20]) =
    (0, some 16600) := by decide
example : result 32 1480 (query 0) [slot 0] = (0, some 1480) := by decide
example : result 32 1480 (query 21) [slot 21] = (0, some 0) := by decide
example : result 31 1480 (query 20) [slot 20] = (1, none) := by decide
