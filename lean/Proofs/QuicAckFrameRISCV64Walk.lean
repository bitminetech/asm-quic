import Proofs.QuicAckFrameRISCV64Byte

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)
open EthLib.Networking.Quic (Varint.encodeList)

variable {off i : Nat}

structure Moving (l : Load .linuxRV) (a : Invocation) (k : Fin 6) (v : Varint)
    (off : Nat) (s t : RAMMachine) (i : Nat) : Prop where
  pc : At (a := a) l t (putBegin k + (54))
  data : Copying .linuxRV a.b (bytes a s) (bytes a t) off v i
  dst : HasWord t 10 (dest a.b (off + i))
  src : HasWord t 11 (source .linuxRV a.b i)
  limit : HasWord t 12 (BitVec.ofNat 64 ((Varint.encodeList v).length - i))
  sp : HasWord t 2 (a.b.fp .linuxRV)
  kept : ∀ j, ¬ (ScratchRegister j ∨ j = .x1) → t.regs.get? j = s.regs.get? j

def walkStep (p : Profile) (b : Buffers) (k : Fin 6) (off i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (putBegin k + 54),fetchWidth (address b.entry (putBegin k + 54)) (putBegin k + 54),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 56),fetchWidth (address b.entry (putBegin k + 56)) (putBegin k + 56),[(.read,source p b i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 60),fetchWidth (address b.entry (putBegin k + 60)) (putBegin k + 60),[(.write,dest b (off + i),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 64),fetchWidth (address b.entry (putBegin k + 64)) (putBegin k + 64),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 66),fetchWidth (address b.entry (putBegin k + 66)) (putBegin k + 66),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 68),fetchWidth (address b.entry (putBegin k + 68)) (putBegin k + 68),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 70),fetchWidth (address b.entry (putBegin k + 70)) (putBegin k + 70),[]⟩]

def walkLog (p : Profile) (b : Buffers) (k : Fin 6) (off i : Nat) : Nat → List Event
  | 0 => [⟨b.entry + BitVec.ofNat 64 (putBegin k + 54),fetchWidth (address b.entry (putBegin k + 54)) (putBegin k + 54),[]⟩]
  | n+1 => walkStep p b k off i ++ walkLog p b k off (i+1) n


structure Copied (l : Load .linuxRV) (a : Invocation) (k : Fin 6) (v : Varint)
    (off : Nat) (s t : RAMMachine) : Prop where
  pc : At (a := a) l t (putBegin k + 72)
  data : Copying .linuxRV a.b (bytes a s) (bytes a t) off v (Varint.encodeList v).length
  dst : HasWord t 10 (dest a.b (off+(Varint.encodeList v).length))
  sp : HasWord t 2 (a.b.fp .linuxRV)
  kept : ∀ j, ¬ (ScratchRegister j ∨ j = .x1) → t.regs.get? j = s.regs.get? j

end Quic.AckFrame.RISCV64
