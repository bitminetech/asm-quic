import Proofs.QuicDerSigGetARM64Memory
import Proofs.QuicDropSpaceRecordsARM64Memory
import Proofs.QuicDropSpaceRecordsARM64Guard
import Proofs.QuicDropSpaceRecordsARM64First
import Proofs.QuicDropSpaceRecordsARM64Cost

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {i : Nat} {d : Bytes}

def ambient (s : State) := {Quic.RecordAt.ARM64.ambient s with sp := 0}

structure Live (c : Call os) (d : Bytes) (s : State) : Prop where
  mem : Context c d 12 s.mem
  sp : s.sp = fp c.a.b
  running : s.status = .Running
  fixed : ambient s = ambient c.s
  x18 : reg s 18 = reg c.s 18 ∧ s.regs.read 31 = c.s.regs.read 31

structure Config (c : Call os) (d : Bytes) (s : State) : Prop extends Live c d s where
  x19 : reg s 19 = conn c.a.b c.a.q
  x20 : reg s 20 = w c.a.q.space
  x27 : reg s 27 = c.a.b.state

structure Ready (c : Call os) (i : Nat) (d : Bytes) (s : State) : Prop extends Config c d s where
  pc : s.pc = addr c.a.b.base 12
  index : reg s 21 = w i

theorem Live.aligned (ok : Live c d s) : s.spAligned = true := by
  apply Quic.DerSigGet.ARM64.spAlignedOf
  rw [ok.sp];exact c.alignedFP

theorem here (b : Word) (i : Nat) (hi : i < 63) : InBody b (.fetch (addr b i)) := by
  change (addr b i - b).toNat < 252
  rw [addr,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat]
  omega

theorem readHere (b p : Word) (n : Nat) : InBody b (.read p n) := trivial
theorem writeHere (b p : Word) (n : Nat) : InBody b (.write p n) := trivial

theorem Route.id (b : Buffers) (s : State) : Route b s [] s :=
  .scalar (.done _) (by simp)

end Quic.DropSpaceRecords.ARM64
