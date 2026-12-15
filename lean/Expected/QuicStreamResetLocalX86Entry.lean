import Expected.QuicStreamResetLocalX86Machine
import Expected.QuicStreamResetLocalContract

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

abbrev OS := Quic.StreamDrop.X86_64.OS
abbrev OS.profile : OS → Profile := Quic.StreamDrop.X86_64.OS.profile

structure Invocation (os : OS) where
  initial : Cpu
  caller : Load os.profile
  callee : Load os.profile
  heapLoad : Load os.profile
  args : Buffers
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop
  input : Input (bytes initial.mem) args

abbrev buffers {os : OS} (a : Invocation os) := a.args

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  sp : a.initial.regs.rsp = (buffers a).sp
  arg0 : a.initial.regs.rdi = (buffers a).state
  arg1 : a.initial.regs.rsi = (buffers a).offset
  arg2 : a.initial.regs.rdx = (buffers a).error
  ret : a.initial.mem.readSize .q (buffers a).sp = (buffers a).ret
  pc : a.initial.rip = load.actualEntry
  live : a.initial.ms = none
  link : Links load a.callee a.heapLoad (buffers a)
  incoming : callerBinding load (buffers a) a.initial.mem.read
  returning : (buffers a).ret = continuation load
  wrapperImage : readsImage a.initial.mem.read load.actualEntry x86Image
  geometry : Geometry os.profile (buffers a)
  stackAligned : a.initial.regs.rsp.toNat % 16 = 8
  directionClear : a.initial.flags.df = false
  codeExecutable : ∀ v, ((buffers a).code os.profile).Contains v → a.executable v ∧ canonical v = true
  canonicalChild : canonical a.callee.actualEntry = true
  canonicalReturn : canonical (continuation load) = true
  readable : ∀ v, (buffers a).stateRegion.Contains v ∨ (buffers a).offsetRegion.Contains v ∨ (buffers a).errorRegion.Contains v ∨
    ((buffers a).stackRead os.profile).Contains v → a.readable v ∧ canonical v = true
  writable : ∀ v, (buffers a).stateRegion.Contains v ∨
    (buffers a).stackWrite.Contains v → a.writable v ∧ canonical v = true

end Quic.StreamResetLocal.X86_64
