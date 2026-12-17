import Proofs.QuicShellReceiveARM64Retry
import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive.ARM64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

theorem linuxTest (x : Word) :
    ConditionHolds .CS (AddWithCarry64 x 4095 false).2 = decide (2^64-4095 ≤ x.toNat) := by
  change (0#65 + (4095#65 + x.setWidth 65)).msb = _
  rw [BitVec.msb_eq_decide]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.toNat_add,BitVec.toNat_setWidth]
  omega

theorem macTest (x : Word) : x.getLsbD 63 = decide (2^63 ≤ x.toNat) := by
  change x.getLsbD (64-1) = _
  rw [← BitVec.msb_eq_getLsbD_last,BitVec.msb_eq_decide]

theorem winTest (x : Word) :
    ConditionHolds .EQ (AddWithCarry32 (x.setWidth 32) 1 false).2 =
    decide (x.setWidth 32 = -1) := by
  change (((0#33 + (1#33 + (x.setWidth 32).setWidth 33)).setWidth 32) == 0#32) = _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_add,
    BitVec.toNat_setWidth,BitVec.toNat_neg,BitVec.toNat_ofNat,BitVec.toNat_one,BitVec.toNat_zero,
    show (1 : BitVec 32).toNat = 1 by rfl,show (1 : BitVec 64).toNat = 1 by rfl,
    show (0 : BitVec 64).toNat = 0 by rfl,show (0 : BitVec 32).toNat = 0 by rfl]
  omega

def outcome (os : OS) (p : Key) (off : Nat) (fd : Word) (r : ShellReceive.Reply)
    (t : State) :=
  Returned (profile os) p (fun _ => r) (reg t 0)
    t.mem.read8 (familyWord os t.mem)
    (.recvfrom 0 off (ShellReceive.request os fd))

structure Responded (os : OS) (p : Key) (s : State) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (r : ShellReceive.Reply) (t : State) : Prop
    extends LoopState os p s w past i off (resume (profile os)) t where
  hit : w.sockets[i]? = some fd
  handle : reg t 22 = fd
  ptr : reg t 23 = plus p.list off
  room : off+2112 ≤ p.extent
  result : outcome os p off fd r t


end Quic.ShellUDP.Receive.ARM64.ReceiveProof
