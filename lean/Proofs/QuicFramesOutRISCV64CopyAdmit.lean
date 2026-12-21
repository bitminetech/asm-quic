import Expected.QuicFramesOutRISCV64CopyImage
import Proofs.QuicFramesOutCopyFacts
import Proofs.QuicFramesOutRISCV64CopyUnique
import Proofs.QuicCopyRISCV64Baseline
import Proofs.QuicFramesOutRISCV64ThroughHeader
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


def payload (a : Invocation) (q : Quic.FramesOut.State) (n : Nat) :=
  copyKey .linuxRV a.b a.calls (a.b.atByte n) (sourceAt a.b q) (sendCount a.b q)

def copyEvents (a : Invocation) (q : Quic.FramesOut.State) (n : Nat) :=
  Quic.Copy.RISCV64.traceAt (payload a q n)

structure AtCopy (a : Invocation) (q : Quic.FramesOut.State) (n : Nat) (s : RAMMachine) : Prop where
  frame : CallFrame a s
  room : PayloadRoom a.b q n
  aligned : copyAligned a.b q n
  amount : wordAt (bytes a s) (cell .linuxRV a.b (countSlot .linuxRV)) = sendWord a.b q
  pc : s.regs.get? .PC = some (a.b.child .copy)
  sp : HasWord s 2 (childSP .linuxRV a.b)
  destination : HasWord s 10 (a.b.atByte n)
  source : HasWord s 11 (sourceAt a.b q)
  size : HasWord s 12 (cell .linuxRV a.b (countSlot .linuxRV))
  link : s.regs.get? .x1 = some (continuation (a.calls (copySite .linuxRV)))

theorem AtCopy.small (k : AtCopy a q n s) : sendCount a.b q < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) k.room.range) (cryptoSmall a.b)

def copyInput (a : Invocation) (r : Quic.FramesOut.State) (d : Nat) (s : RAMMachine) :
    Quic.Copy.RISCV64.Input :=
  ⟨⟨a.b.child .copy,(payload a r d).dst,(payload a r d).src,cell .linuxRV a.b (countSlot .linuxRV),s⟩,
    mapping a s,a.physical,childSP .linuxRV a.b⟩

theorem copy_amount (e : Loaded l a) (k : AtCopy a q n s) :
    (copyInput a q n s).call.remaining (mapping a s) = sendWord a.b q :=
  (mappedWord (a := a) (s := s) (subvalid e.geometry.stack (countArea e.geometry)) rfl).trans k.amount

theorem copy_length (e : Loaded l a) (k : AtCopy a q n s) :
    ((copyInput a q n s).call.remaining (mapping a s)).toNat = sendCount a.b q := by
  rw [copy_amount e k,sendWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt k.small]

theorem copy_key (e : Loaded l a) (k : AtCopy a q n s) :
    Quic.Copy.RISCV64.key (a.calls (copySite .linuxRV)) (copyInput a q n s) = payload a q n := by
  change (⟨a.b.child .copy,(payload a q n).dst,(payload a q n).src,cell .linuxRV a.b (countSlot .linuxRV),
    childSP .linuxRV a.b,continuation (a.calls (copySite .linuxRV)),((copyInput a q n s).call.remaining (mapping a s)).toNat⟩ :
    Copy.Registered.Public) = _
  rw [copy_length e k]
  rfl

theorem payloadValid (g : Geometry .linuxRV a.b) : a.b.payload.Valid := by
  by_cases empty : a.b.cryptoSize = 0
  · simp only [Buffers.payload,Quic.Baseline.Region.Valid,empty]
    all_goals have := BitVec.isLt a.b.source;omega
  exact subvalid g.state (inside_offset g.state (g.extent empty).2 (Nat.pos_of_ne_zero empty))

theorem payloadInside (g : Geometry .linuxRV a.b) {v : Address} {w : Nat}
    (hit : inside a.b.payload v w) (pos : 0 < w) : inside a.b.state v w := by
  have ne : a.b.cryptoSize ≠ 0 := by simp only [inside,Buffers.payload] at hit;omega
  exact subinside (inside_offset g.state (g.extent ne).2 (Nat.pos_of_ne_zero ne)) hit

theorem copy_geometry (e : Loaded l a) (k : AtCopy a q n s) (z : CopyImage a) :
    Copy.Registered.EntryGeometry .linuxRV (payload a q n) :=
  k.room.grant e.geometry a.calls k.aligned z.valid z.wire

end Quic.FramesOut.RISCV64
