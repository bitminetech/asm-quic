import Expected.QuicCertExtsX86Engine
import Expected.QuicCertExtsLayout
import Expected.QuicCertExtsX86Children

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.CertExts.Registered

structure Invocation (os : OS) where
  initial : Cpu
  caller : Load os.profile
  callee : Calls os.profile
  b : Buffers
  input : Input
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop

structure Text {os : OS} (a : Invocation os) (m : Mem) : Prop where
  prefixCode : ∀ i < Quic.DerNext.X86_64.prefixImage.length,
    m.read (DerNext.address a.b.derEntry i) = Quic.DerNext.X86_64.prefixImage[i]!.toBitVec
  parser : Quic.DerNext.X86_64.HasImage (a.b.derEntry + 4) m
  policy : Quic.ExtUnderstood.X86_64.HasImage a.b.policyEntry m
  wrapper : readsImage m.read a.b.entry x86Image

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  link : Resolved load a.callee a.b
  geometry : Geometry os.profile a.b
  source : Source a.b (bytes a.initial.mem) a.input
  pc : a.initial.rip = a.b.entry
  live : a.initial.ms = none
  stack : a.initial.regs.rsp = a.b.sp
  returning : a.initial.mem.readSize .q a.b.sp = a.b.ret
  base : a.initial.regs.rdi = a.b.base
  output : a.initial.regs.rdx = a.b.output
  span : a.initial.regs.rsi = a.b.span
  direction : a.initial.flags.df = false
  incoming : callerBinding load a.b a.initial.mem.read
    (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i))
  text : ∀ m : Mem, Immutable os.profile a.b m.read a.initial.mem.read → Text a m
  executable : ∀ v, Executable os.profile a.b v → a.executable v ∧ canonical v = true
  canonicalReturn : canonical a.b.ret = true
  readable : ∀ v, Readable os.profile a.b v → a.readable v ∧ canonical v = true
  writable : ∀ v, Writable os.profile a.b v → a.writable v ∧ canonical v = true

end Quic.CertExts.X86_64
