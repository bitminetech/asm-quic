import Expected.QuicConnTellRISCV64CopyImage
import Proofs.QuicConnTellCopyFacts
import Proofs.QuicConnTellRISCV64CopyUnique
import Proofs.QuicCopyRISCV64Baseline
import Proofs.QuicConnTellRISCV64PublishConn
import Proofs.QuicConnTellMove

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.ConnTell.Registered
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

variable {q : Move}


def payload (a : Invocation) (q : Move) (n : Nat) :=
  copyKey .linuxRV q.key a.b a.calls (q.dst) (q.src) (n)

def copyEvents (a : Invocation) (q : Move) (n : Nat) :=
  Quic.Copy.RISCV64.traceAt (payload a q n)

structure AtCopy (a : Invocation) (q : Move) (n : Nat) (s : RAMMachine) : Prop where
  frame : CallFrame a s
  room : PayloadRoom a.b q n
  amount : wordAt (bytes a s) (cell .linuxRV a.b (countSlot .linuxRV)) = BitVec.ofNat 64 n
  pc : s.regs.get? .PC = some (a.b.child .copy)
  sp : HasWord s 2 (childSP .linuxRV a.b)
  destination : HasWord s 10 (q.dst)
  source : HasWord s 11 (q.src)
  size : HasWord s 12 (cell .linuxRV a.b (countSlot .linuxRV))
  link : s.regs.get? .x1 = some (continuation (a.calls (copySite .linuxRV q.key)))

theorem AtCopy.small (k : AtCopy a q n s) : n < 2^64 :=
  k.room.small

def copyInput (a : Invocation) (r : Move) (d : Nat) (s : RAMMachine) :
    Quic.Copy.RISCV64.Input :=
  ⟨⟨a.b.child .copy,(payload a r d).dst,(payload a r d).src,cell .linuxRV a.b (countSlot .linuxRV),s⟩,
    mapping a s,a.physical,childSP .linuxRV a.b⟩

theorem copy_amount (e : Loaded l a) (k : AtCopy a q n s) :
    (copyInput a q n s).call.remaining (mapping a s) = BitVec.ofNat 64 n :=
  (mappedWord (a := a) (s := s) (subvalid e.geometry.stack (countArea e.geometry)) rfl).trans k.amount

theorem copy_length (e : Loaded l a) (k : AtCopy a q n s) :
    ((copyInput a q n s).call.remaining (mapping a s)).toNat = n := by
  rw [copy_amount e k,BitVec.toNat_ofNat,Nat.mod_eq_of_lt k.small]

theorem copy_key (e : Loaded l a) (k : AtCopy a q n s) :
    Quic.Copy.RISCV64.key (a.calls (copySite .linuxRV q.key)) (copyInput a q n s) = payload a q n := by
  change (⟨a.b.child .copy,(payload a q n).dst,(payload a q n).src,cell .linuxRV a.b (countSlot .linuxRV),
    childSP .linuxRV a.b,continuation (a.calls (copySite .linuxRV q.key)),((copyInput a q n s).call.remaining (mapping a s)).toNat⟩ :
    Copy.Registered.Public) = _
  rw [copy_length e k]
  rfl

theorem copy_geometry (e : Loaded l a) (k : AtCopy a q n s) (z : CopyImage a) :
    Copy.Registered.EntryGeometry .linuxRV (payload a q n) :=
  k.room.grant e.geometry a.calls z.valid z.wire

end Quic.ConnTell.RISCV64
