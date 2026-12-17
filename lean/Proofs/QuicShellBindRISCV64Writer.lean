import Proofs.QuicShellBindSupply
import Proofs.QuicShellBindRISCV64Attach
import Proofs.QuicShellBindFlow

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {env : ShellBind.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellBind (Input Replies)
variable {w : Input} {i off : Nat} {fd : Word}

open Quic.ShellSockaddr (Family nativeFamily nativeLength)
open Quic.ShellSockaddr.RISCV64 (read)
def writer : Writer RAMMachine where
  get := fun t i => t.mem[i]?
  put := patchRAM
  frame := RetainsRAM
  refl := RetainsRAM.refl
  extend := fun _ t a b h => h.trans (RetainsRAM.patchByte t a b)
  hit := patchRAM_at
  outside := patchRAM_outside

theorem familyBytes (c : Layout) (s : RAMMachine) (v : Address) (f : Family) (env : Replies)
    (src : ∀ i < 32, read s (c.physical (plus v i)) = nativeByte .linux f env i) :
    (mappedBytes (c.snapshot s) v 2).zeroExtend 64 = BitVec.ofNat 64 (nativeFamily .linux f) := by
  have a : read s (c.physical v) = nativeByte .linux f env 0 := by simpa [plus] using src 0 (by decide)
  have b : read s (c.physical (v+1#64)) = nativeByte .linux f env 1 := src 1 (by decide)
  simp only [mappedBytes,Layout.snapshot,a,b]
  simp [nativeByte]
  cases f <;> rfl

theorem sizeBytes (c : Layout) (s : RAMMachine) (v : Address) (f : Family)
    (src : ∀ i < 4, read s (c.physical (plus v i)) = sizeByte f i) :
    intAt c s v = BitVec.ofNat 64 (nativeLength f) := by
  have b0 : read s (c.physical v) = sizeByte f 0 := by simpa [plus] using src 0 (by decide)
  have b1 : read s (c.physical (v+1#64)) = sizeByte f 1 := src 1 (by decide)
  have b2 : read s (c.physical (v+2#64)) = sizeByte f 2 := src 2 (by decide)
  have b3 : read s (c.physical (v+3#64)) = sizeByte f 3 := src 3 (by decide)
  simp only [intAt,mappedBytes,Layout.snapshot,BitVec.add_assoc,BitVec.reduceAdd,BitVec.add_zero,b0,b1,b2,b3]
  skip
  cases f <;> rfl

theorem physicalLocations (e : Loaded c l p s) :
    ∀ i < 36, ∀ j < 36, c.physical (plus (addr .linuxRV p) i) =
      c.physical (plus (addr .linuxRV p) j) → i = j := by
  intro i hi j hj eq
  change c.physical (plus (p.frame .bind .linuxRV) 112 + BitVec.ofNat 64 i) =
    c.physical (plus (p.frame .bind .linuxRV) 112 + BitVec.ofNat 64 j) at eq
  rw [Bind.plus_add,Bind.plus_add,e.native.stackMap _ (by omega),e.native.stackMap _ (by omega)] at eq
  have := plusInj _ (by omega) (by omega) eq
  omega

end Quic.ShellUDP.Bind.RISCV64.BindProof
