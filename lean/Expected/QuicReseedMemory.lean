import Reference.QuicReseed
import Expected.QuicReseedLinked

namespace Quic.Reseed
open Quic.Baseline

abbrev View := Address → BitVec 8
abbrev Words := Address → Address

def offset (a : Address) (n : Nat) := a + BitVec.ofNat 64 n

def collect (m : View) (a : Address) (n : Nat) :=
  (List.range n).map fun i => UInt8.ofBitVec (m (offset a i))

def packedWord (read : Words) (key entropy : Address) (i : Nat) : Address :=
  if i = 0 then 88 else if i = 1 then 24 else if i = 2 then 64 else
  if i < 7 then read (offset key (8*(i-3))) else read (offset entropy (8*(i-7)))

def Packed (read written : Words) (key entropy block : Address) :=
  ∀ i < 11, written (offset block (8 * i)) = packedWord read key entropy i

def LittleEndian (words : Words) (m : View) :=
  ∀ a i, i < 8 → (words a).extractLsb' (8 * i) 8 = m (offset a i)

def Updated (m t : View) (key entropy : Address) :=
  collect t key 32 = update (collect m key 32) (collect m entropy 32)

end Quic.Reseed
