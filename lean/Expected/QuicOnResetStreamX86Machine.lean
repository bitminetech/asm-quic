import Expected.QuicOnResetStreamX86Engine
import Expected.QuicOnResetStreamX86Lease
import Expected.QuicOnResetStreamX86LimitLease
import Expected.QuicOnResetStreamX86ABI
import Expected.QuicOnResetStreamMachine

namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

structure Entry (os : OS) where
  call : Invocation os
  owned : Owned call.input

noncomputable def machine (os : OS) : Machine os.profile (Entry os) Cpu where
  cpu := engine
  initial a := a.call.initial
  buffers a := a.call.b
  children a := children a.call
  loaded l a := Loaded l a.call ∧ Lease a.call ∧ DropLease a.call ∧ LimitLease a.call
  memory _ s := bytes s.mem
  status := fun s => s.regs.rax
  abi a := restores a.call
  input a := a.call.input
  owned a := a.owned

def LinuxExpected : Prop := Equal (requirements (machine .linux))
def MacosExpected : Prop := Equal (requirements (machine .macos))
def WindowsExpected : Prop := Equal (requirements (machine .windows))

end Quic.OnResetStream.X86_64
