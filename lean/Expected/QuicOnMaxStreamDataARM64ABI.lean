import Expected.QuicOnMaxStreamDataARM64Platform

namespace Quic.OnMaxStreamData.ARM64

open Arm64
open Quic.Baseline Quic.OnMaxStreamData.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

/-- The model distinguishes the architectural X registers from raw register-file
    storage. Encoding 31 reads XZR as a GPR. SP has its own equality. -/
noncomputable def restores {os : OS} (a : Invocation os) (r : State) : Prop :=
    r.pc = a.b.ret ∧ r.sp = a.initial.sp ∧
    r.status = .Running ∧ r.vregs = a.initial.vregs ∧ r.tpidrEl0 = a.initial.tpidrEl0 ∧
    r.fpsr = a.initial.fpsr ∧
    (∀ j : BitVec 5, 18 ≤ j.toNat → r.readReg64 (.gpr j) = a.initial.readReg64 (.gpr j)) ∧
    ∀ v, r.mem.perm v = a.initial.mem.perm v
end Quic.OnMaxStreamData.ARM64
