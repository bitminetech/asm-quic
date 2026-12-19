import Proofs.QuicFrameStreamRISCV64Record

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


structure Active (a : Invocation) (xs : List Address) (k : Address) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  words : Records .linuxRV a.b (bytes a s) xs
  state : HasWord s 9 (a.b.state)
  packet : HasWord s 18 (a.b.packet)
  output : HasWord s 19 (a.b.output)
  kind : HasWord s 20 (BitVec.ofNat 64 a.input.q.kind)
  stop : HasWord s 11 (BitVec.ofNat 64 a.input.q.stop)
  src : HasWord s 10 (a.b.packet)
  ptr : HasWord s 12 ((buffers a).args .linuxRV + BitVec.ofNat 64 (8*xs.length))
  mask : HasWord s 6 (k)
  init : Initialized s

structure Reading (a : Invocation) (xs : List Address) (k : Address) (i : Nat) (s : RAMMachine) : Prop where
  fixed : Active a xs k s
  cursor : HasWord s 5 (BitVec.ofNat 64 i)

structure Produced (a : Invocation) (xs : List Address) (k : Address) (i : Nat)
    (v : Address) (s : RAMMachine) : Prop where
  reading : Reading a xs k i s
  result : HasWord s 15 (v)

structure Accumulating (a : Invocation) (xs : List Address) (k : Address) (i endAt : Nat)
    (v : Address) (s : RAMMachine) : Prop where
  partialValue : Produced a xs k i v s
  bound : HasWord s 14 (BitVec.ofNat 64 endAt)

variable {xs : List Address} {k v : Address} {i : Nat}

end Quic.FrameStream.RISCV64
