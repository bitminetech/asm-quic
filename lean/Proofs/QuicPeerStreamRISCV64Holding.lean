import Proofs.QuicPeerStreamRISCV64Push
import Proofs.QuicPeerStreamRequest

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

structure Control (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (frameBase (buffers a))
  state : HasWord s 22 (a.b.state)
  output : HasWord s 21 (a.b.output)
  conn : HasWord s 9 (a.b.state + BitVec.ofNat 64 a.input.layout.base.conn)
  owner : wordAt (bytes a s) ((buffers a).localBase .linuxRV) = BitVec.ofNat 64 a.input.layout.base.conn

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) (e : Loaded load a) {off : Nat}
    (pc : s.regs.get? .PC = some (address (buffers a).entry off)) : At (a := a) load s off :=
  ⟨by rwa [← e.entry], c.frame.1⟩

theorem local_address (a : Invocation) :
    frameBase (buffers a) + 112 = (buffers a).localBase .linuxRV := by
  rfl

theorem protect_saved (e : Loaded load a) (spill : Spill (saveBase (buffers a)) (saved a) m)
    (w : Address) : Spill (saveBase (buffers a)) (saved a) (written m ((buffers a).localBase .linuxRV) w) := by
  apply spill.keep
  intro i hi
  apply wordPreserved
  have pos := e.geometry.locals.2.1
  change i < 13 at hi
  have eq : Registered.frame .linuxRV = 144 := by rfl
  have ofs : localAt .linuxRV = 112 := by rfl
  have addr := (e.geometry.slot (n := 8) (save_position a i) (by rw [eq]; omega)
    (by decide) (by omega)).2.1
  rw [addr,pos,ofs]
  omega

end Quic.PeerStream.RISCV64
