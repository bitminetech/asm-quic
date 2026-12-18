import Expected.QuicCertExtsX86Engine
import Expected.QuicCertExtsX86ABI
import Expected.QuicCertExtsMachine

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

def machine (os : OS) : Machine os.profile (Invocation os) Cpu where
  cpu := engine
  initial a := a.initial
  buffers a := a.b
  children a := children os a.callee
  loaded l a := Loaded l a
  memory _ s := bytes s.mem
  status := fun s => s.regs.rax
  abi a := restores a
  input a := a.input

def LinuxExpected : Prop := Equal (requirements (machine .linux))
def MacosExpected : Prop := Equal (requirements (machine .macos))
def WindowsExpected : Prop := Equal (requirements (machine .windows))

end Quic.CertExts.X86_64
