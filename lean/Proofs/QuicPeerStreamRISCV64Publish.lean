import Proofs.QuicPeerStreamRISCV64Limits

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Epilogue (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (frameBase (buffers a))

variable {m : Bytes}

theorem Epilogue.atPC (c : Epilogue a m s) (e : Loaded load a) {off : Nat}
    (pc : s.regs.get? .PC = some (address (buffers a).entry off)) : At (a := a) load s off :=
  ⟨by rwa [← e.entry], c.frame.1⟩

structure Publish (a : Invocation) (m : Bytes) (s : RAMMachine) (code offset : Address) : Prop where
  base : Epilogue a m s
  output : HasWord s 21 (a.b.output)
  pc : s.regs.get? .PC = some (address (buffers a).entry 186)
  error : HasWord s 10 (code)
  offsetEq : HasWord s 13 (offset)

theorem Control.epilogue (c : Control a m s) : Epilogue a m s :=
  ⟨c.frame,c.view,c.spill,c.sp⟩

theorem Shifted.epilogue (c : Shifted a m s) : Epilogue a m s :=
  ⟨c.frame,c.view,c.spill,c.sp⟩


end Quic.PeerStream.RISCV64
