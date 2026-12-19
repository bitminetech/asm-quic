import Proofs.QuicTPWriteRISCV64Byte

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 8} {ptr : Address} {xs : List UInt8}

open Quic.Put24.Contract (Profile)

variable {off i : Nat}

structure Moving (l : Load .linuxRV) (a : Invocation) (k : Fin 8) (ptr : Address) (xs : List UInt8)
    (off : Nat) (s t : RAMMachine) (i : Nat) : Prop where
  pc : At (a := a) l t (moveBase k + (if i = xs.length then 18 else 2))
  data : Copying .linuxRV a.b (bytes a s) (bytes a t) off ptr xs i
  dst : HasWord t 10 (dest a.b (off + i))
  src : HasWord t 11 (source ptr i)
  limit : HasWord t 12 (BitVec.ofNat 64 (xs.length - i))
  sp : HasWord t 2 (a.b.fp .linuxRV)
  kept : ∀ j, ¬ (ScratchRegister j ∨ j = .x1) → t.regs.get? j = s.regs.get? j

def walkStep (ptr : Address) (b : Buffers) (k : Fin 8) (off i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (moveBase k + 2),fetchWidth (address b.entry (moveBase k + 2)) (moveBase k + 2),[(.read,source ptr i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (moveBase k + 6),fetchWidth (address b.entry (moveBase k + 6)) (moveBase k + 6),[(.write,dest b (off + i),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (moveBase k + 10),fetchWidth (address b.entry (moveBase k + 10)) (moveBase k + 10),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (moveBase k + 12),fetchWidth (address b.entry (moveBase k + 12)) (moveBase k + 12),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (moveBase k + 14),fetchWidth (address b.entry (moveBase k + 14)) (moveBase k + 14),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (moveBase k + 16),fetchWidth (address b.entry (moveBase k + 16)) (moveBase k + 16),[]⟩]

def walkLog (ptr : Address) (b : Buffers) (k : Fin 8) (off i : Nat) : Nat → List Event
  | 0 => []
  | n+1 => walkStep ptr b k off i ++ walkLog ptr b k off (i+1) n

structure Copied (l : Load .linuxRV) (a : Invocation) (k : Fin 8) (ptr : Address) (xs : List UInt8)
    (off : Nat) (s t : RAMMachine) : Prop where
  pc : At (a := a) l t (moveBase k + 18)
  data : Copying .linuxRV a.b (bytes a s) (bytes a t) off ptr xs xs.length
  dst : HasWord t 10 (dest a.b (off+xs.length))
  sp : HasWord t 2 (a.b.fp .linuxRV)
  kept : ∀ j, ¬ (ScratchRegister j ∨ j = .x1) → t.regs.get? j = s.regs.get? j

end Quic.TPWrite.RISCV64
