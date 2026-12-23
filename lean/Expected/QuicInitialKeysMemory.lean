import Reference.QuicInitialKeys
import Expected.QuicInitialDeriveMemory

namespace Quic.InitialKeys
open Quic.HkdfExtract (Addr within)
open Quic.InitialDerive (Args input Progress)
open Quic.ExpandLabel (Reader)

def result (p : Args) (n : Nat) (m : Reader) := reference n (input p 20 m)

def Post (lo : Addr) (size : Nat) (p : Args) (n : Nat) (m t : Reader) (status : Addr) :=
  status = BitVec.ofNat 64 (result p n m).1 ∧
  Progress lo size p m t (result p n m).2 ∧
  (status ≠ 0 → ∀ a, ¬within lo size a → t a = m a)

end Quic.InitialKeys
