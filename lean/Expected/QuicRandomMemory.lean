import Expected.QuicRandomLoop
import Expected.QuicRandomLinked
import Expected.QuicReseedMemory

namespace Quic.Random
open Quic.Baseline
export Quic.Reseed (View Words offset collect LittleEndian)

def packedWord (read : Words) (key : Address) (i : Nat) : Address :=
  if i = 0 then 64 else if i = 1 then 24 else if i = 2 then 40 else
  read (offset key (8*(i-3)))

def Packed (read written : Words) (key buf : Address) :=
  ∀ i < 8, written (offset buf (8 * i)) = packedWord read key i

def Effect (m t : View) (read written : Words) (key dst : Address) (n : Nat) :=
  let result := draw (collect m key 32) (read (key+32)) n
  collect t dst n = result.1 ∧ written (key+32) = result.2 ∧
    collect t key 32 = collect m key 32

end Quic.Random
