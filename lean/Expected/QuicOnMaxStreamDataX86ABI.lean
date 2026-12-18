import Expected.QuicOnMaxStreamDataX86Platform

namespace Quic.OnMaxStreamData.X86_64

open X86
open Quic.Baseline Quic.OnMaxStreamData.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

noncomputable def restores {os : OS} (a : Invocation os) (r : Cpu) : Prop :=
    r.rip = a.b.ret ∧ r.regs.rsp = a.initial.regs.rsp + 8 ∧ r.ms = none ∧
    (∀ j, Quic.HeapFree.X86_64.preserved j → r.regs.get j = a.initial.regs.get j) ∧
    Quic.HeapFree.X86_64.ambient r = Quic.HeapFree.X86_64.ambient a.initial
end Quic.OnMaxStreamData.X86_64
