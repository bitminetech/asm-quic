import Proofs.QuicShellBindSupply
import Proofs.QuicShellBindX86Attach

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

open Quic.ShellSockaddr (Family nativeFamily nativeLength)
def writer : Writer Mem where
  get := fun m i => if i < 2^64 then some (m.read (BitVec.ofNat 64 i)) else none
  put := Mem.write
  frame := fun _ _ => True
  refl := fun _ => trivial
  extend := fun _ _ _ _ _ => trivial
  hit := by intro m a b;simp [a.isLt,Mem.read,Mem.write]
  outside := by
    intro m a b i ne
    by_cases lt : i < 2^64
    · have diff : BitVec.ofNat 64 i ≠ a := fun eq => ne (by
        rw [← eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt])
      simp [Mem.read,Mem.write,diff,Ne.symm diff,lt]
    · simp [lt]

theorem familyBytes (os : OS) (m : Mem) (v : Address) (f : Family) (env : Replies)
    (src : ∀ i < 32, m.read (plus v i) = nativeByte os f env i) :
    familyWord os m v = BitVec.ofNat 64 (nativeFamily os f) := by
  have a : m.read v = nativeByte os f env 0 := by simpa [plus] using src 0 (by decide)
  have b : m.read (v+1#64) = nativeByte os f env 1 := src 1 (by decide)
  cases os <;> simp [familyWord,ShellAddress.familyOffset,Mem.readSize,Mem.readN,Size.bytes,a,b,nativeByte]
  all_goals cases f <;> rfl

theorem sizeBytes (s : Mem) (v : Address) (f : Family)
    (src : ∀ i < 4, s.read (plus v i) = sizeByte f i) :
    intAt s v = BitVec.ofNat 64 (nativeLength f) := by
  have b0 : s.read v = sizeByte f 0 := by simpa [plus] using src 0 (by decide)
  have b1 : s.read (v+1#64) = sizeByte f 1 := src 1 (by decide)
  have b2 : s.read (v+2#64) = sizeByte f 2 := src 2 (by decide)
  have b3 : s.read (v+3#64) = sizeByte f 3 := src 3 (by decide)
  simp only [intAt,Mem.readSize,Mem.readN,Size.bytes,BitVec.add_assoc,BitVec.reduceAdd,BitVec.add_zero,b0,b1,b2,b3]
  erw [b1]
  cases f <;> rfl

end Quic.ShellUDP.Bind.X86_64.BindProof
