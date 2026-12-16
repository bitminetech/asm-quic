import Expected.QuicHandshakeCompleteX86Local
import Expected.QuicHandshakeCompleteInput

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

abbrev OS := Quic.StreamDropRx.X86_64.OS
abbrev OS.profile : OS → Profile := Quic.StreamDropRx.X86_64.OS.profile

structure Invocation (os : OS) where
  initial : Cpu
  caller : Load os.profile
  extent : Nat
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop
  input : Input (bytes initial.mem)
    ⟨caller.actualEntry, initial.regs.rdi, initial.regs.rsi,
      initial.regs.rsp, initial.mem.readSize .q initial.regs.rsp, extent⟩

def buffers {os : OS} (a : Invocation os) : Buffers :=
  let s := a.initial
  ⟨a.caller.actualEntry, s.regs.rdi, s.regs.rsi,
    s.regs.rsp, s.mem.readSize .q s.regs.rsp, a.extent⟩

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  pc : a.initial.rip = load.actualEntry
  live : a.initial.ms = none
  incoming : callerBinding load (buffers a) a.initial.mem.read
  returning : (buffers a).ret = continuation load
  wrapperImage : readsImage a.initial.mem.read load.actualEntry x86Image
  geometry : Geometry os.profile (buffers a)
  stackAligned : a.initial.regs.rsp.toNat % 16 = 8
  directionClear : a.initial.flags.df = false
  codeExecutable : ∀ v, ((buffers a).code os.profile).Contains v → a.executable v ∧ canonical v = true
  canonicalReturn : canonical (continuation load) = true
  readable : ∀ v, (buffers a).ram.Contains v ∨ (buffers a).input.Contains v ∨
    ((buffers a).stackRead os.profile).Contains v → a.readable v ∧ canonical v = true
  writable : ∀ v, (buffers a).ram.Contains v ∨
    ((buffers a).stackWrite os.profile).Contains v → a.writable v ∧ canonical v = true

end Quic.HandshakeComplete.Machine.X86_64
