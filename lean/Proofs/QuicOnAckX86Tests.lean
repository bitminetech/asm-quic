import Proofs.QuicOnAckX86Compare

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)

theorem cmpNE (x y : Val) (f : Flags) :
    Cc.ne.eval (Flags.sub .q x y f) = decide (x ≠ y) := by
  change (!Cc.e.eval (Flags.sub .q x y f)) = _
  rw [sameValue];simp

theorem cmpLE (x y : Val) (f : Flags) :
    Cc.be.eval (Flags.sub .q x y f) = decide (x.toNat ≤ y.toNat) := by
  change (Cc.b.eval (Flags.sub .q x y f) || Cc.e.eval (Flags.sub .q x y f)) = _
  rw [unsignedBelow,sameValue]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,← BitVec.toNat_inj]
  omega

structure Comparing (a : Invocation os) (q : Request) (k : SpaceID) (m : Bytes)
    (s : Cpu) (i : Nat) : Prop where
  active : Active a q s i
  bank : Installed os.profile a.b m (bytes s.mem) ((24,k.ptr a.b)::frozen a q m)
  ptr : s.regs.rax = (k.ptr a.b)
  high : s.regs.rcx = (largest a.b m)
  old : s.regs.rdx = (prior a.b m k)

end Quic.OnAck.X86_64
