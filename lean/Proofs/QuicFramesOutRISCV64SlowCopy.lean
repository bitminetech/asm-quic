import Proofs.QuicFramesOutRISCV64InlineStart
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
variable {i : Nat} {base : Bytes}


def slowLog (b : Buffers) (q : Quic.FramesOut.State) :=
  inlineStartLog b ++ byteLog b q 0 (sendCount b q)

theorem slowCost (b : Buffers) (q : Quic.FramesOut.State) :
    (slowLog b q).length ≤ 7*sendCount b q + 8 := by
  have start : (inlineStartLog b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
  have := byteLogCost b q 0 (sendCount b q)
  simp only [slowLog,List.length_append]
  omega

theorem slowSame {q' : Quic.FramesOut.State} (same : Same q q') (b : Buffers) :
    slowLog b q = slowLog b q' := by
  unfold slowLog
  rw [byteLogSame same,sendCountSame same]

theorem slowCopy (e : Loaded l a) (before : Pointers l a s 704 q)
    (go : emitCrypto a.b q = true) (bad : ¬copyAligned a.b q (payloadStart a.b q)) :
    ∃ t, Path engine .linuxRV a.b (slowLog a.b q) s t ∧
      Scoped .linuxRV a.b (slowLog a.b q) ∧ PayloadDone l a t q := by
  obtain ⟨u,setup,start⟩ := startInline e before go bad
  obtain ⟨m,bank,view⟩ := before.state
  have room := payloadRoomOf go
  have enough : a.b.start + (headerState a.b q).app.wire.length + (payloadBytes a.b q (bytes a a.initial)).length ≤ 1184 := by
    rw [headerLength,room.length];exact room.fit
  obtain ⟨v,run,h,wrote,dst⟩ := inlineWalk e start
  have scope := byteLogScope e room start.remaining
  have state := bank.drop.drop.extendView (u := (bytes a v)) e.geometry view enough (by rw [headerLength];exact wrote)
  have covered := (inlineStartScope e).append scope
  exact ⟨v,setup.append run,covered,h,dst,state⟩

end Quic.FramesOut.RISCV64
