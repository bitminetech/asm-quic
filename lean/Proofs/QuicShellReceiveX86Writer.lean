import Proofs.QuicShellReceiveX86Prepare
import Proofs.QuicShellReceiveImage

namespace Quic.ShellUDP.Receive.X86_64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

open Quic.ShellSockaddr (nativeFamily nativeLength)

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

theorem familyBytes (os : OS) (m : Mem) (v : Address) (d : Datagram)
    (src : ∀ i < 32, m.read (plus v i) = nativeByte os d i) :
    familyWord os m v = BitVec.ofNat 64 (nativeFamily os d.family) := by
  have a : m.read v = nativeByte os d 0 := by simpa [plus] using src 0 (by decide)
  have b : m.read (v+1#64) = nativeByte os d 1 := src 1 (by decide)
  cases os <;> simp [familyWord,ShellAddress.familyOffset,Mem.readSize,Mem.readN,Size.bytes,a,b,nativeByte]
  all_goals cases d.family <;> rfl

end Quic.ShellUDP.Receive.X86_64.ReceiveProof
