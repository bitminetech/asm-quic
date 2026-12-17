import Proofs.QuicShellReceiveX86Retry
import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive.X86_64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

theorem macTest (x : Word) (b : Bool) (f : Flags) :
    Cc.s.eval (Flags.logic .q x b f) = decide (2^63 ≤ x.toNat) := by
  simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.msb,Value.trunc_q]
  change x.getLsbD (64-1) = _
  rw [← BitVec.msb_eq_getLsbD_last,BitVec.msb_eq_decide]

theorem truncD (x : Word) : Value.trunc .d x = (x.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  change (x &&& 4294967295#64).toNat = _
  rw [BitVec.toNat_and]
  change x.toNat &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp [BitVec.toNat_setWidth]
  omega

theorem winTest (x : Word) (f : Flags) :
    Cc.e.eval (Flags.sub .d (Value.trunc .d x) (Value.trunc .d (-1)) f) =
    decide (x.setWidth 32 = -1) := by
  simp only [Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,Value.trunc,BitVec.and_assoc,BitVec.and_self]
  change (Value.trunc .d (Value.trunc .d x - Value.trunc .d (-1)) == 0) = _
  rw [truncD,truncD,truncD]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_sub,
    BitVec.toNat_setWidth,BitVec.toNat_neg,BitVec.toNat_ofNat,BitVec.toNat_one,BitVec.toNat_zero,
    show (1 : BitVec 32).toNat = 1 by rfl,show (1 : BitVec 64).toNat = 1 by rfl,
    show (0 : BitVec 64).toNat = 0 by rfl,show (0 : BitVec 32).toNat = 0 by rfl]
  omega

def outcome (os : OS) (p : Key) (off : Nat) (fd : Word) (r : ShellReceive.Reply)
    (t : Cpu) :=
  Returned (profile os) p (fun _ => r) t.regs.rax
    t.mem.read (familyWord os t.mem)
    (.recvfrom 0 off (ShellReceive.request os fd))

structure Responded (os : OS) (p : Key) (s : Cpu) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (r : ShellReceive.Reply) (t : Cpu) : Prop
    extends LoopState os p s w past i off (resume (profile os)) t where
  hit : w.sockets[i]? = some fd
  handle : t.regs.r13 = fd
  ptr : t.regs.r14 = plus p.list off
  room : off+2112 ≤ p.extent
  result : outcome os p off fd r t


end Quic.ShellUDP.Receive.X86_64.ReceiveProof
