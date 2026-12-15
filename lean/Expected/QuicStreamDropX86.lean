import Expected.QuicStreamDropContract
import Expected.QuicHeapFreeX86

namespace Quic.StreamDrop.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamDrop.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xec :: 0x18 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩
  | 0x48 :: 0x8b :: 0x06 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 0x48 :: 0x01 :: 0xf8 :: _ => some ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
  | 0x48 :: 0x89 :: 0x3c :: 0x24 :: _ => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x08 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
  | 0x48 :: 0x8b :: 0x4c :: 0x24 :: 0x08 :: _ =>
    some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩
  | 0x48 :: 0x8b :: 0x51 :: 0x48 :: _ =>
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 72}), 4⟩
  | 0x48 :: 0x85 :: 0xd2 :: _ => some ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 0x74 :: d :: _ => some ⟨.jcc .e d.toBitVec.toInt, 2⟩
  | 0x48 :: 0x8b :: 0x3c :: 0x24 :: _ => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩
  | 0x48 :: 0x8b :: 0x04 :: 0x17 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rdx}), 4⟩
  | 0x48 :: 0x89 :: 0x41 :: 0x48 :: _ =>
    some ⟨.mov .q (.mem {base := some .rcx, disp := 72}) (.reg .rax), 4⟩
  | 0x48 :: 0x89 :: 0x54 :: 0x24 :: 0x10 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x10 :: _ =>
    some ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩
  | 0xe8 :: a :: b :: c :: d :: _ =>
    some ⟨.call (.rel (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).toInt), 5⟩
  | 0xeb :: d :: _ => some ⟨.jmp (.rel d.toBitVec.toInt), 2⟩
  | 0x48 :: 0xc7 :: 0x41 :: 0x50 :: 0 :: 0 :: 0 :: 0 :: _ =>
    some ⟨.mov .q (.mem {base := some .rcx, disp := 80}) (.imm 0), 8⟩
  | 0x48 :: 0xc7 :: 0x81 :: 0x80 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: _ =>
    some ⟨.mov .q (.mem {base := some .rcx, disp := 128}) (.imm 0), 11⟩
  | 0x48 :: 0xf7 :: 0x41 :: 0x30 :: 0 :: 1 :: 0 :: 0 :: _ =>
    some ⟨.bin .test .q (.mem {base := some .rcx, disp := 48}) (.imm 256), 8⟩
  | 0x48 :: 0x29 :: 0xf9 :: _ => some ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩
  | 0x48 :: 0x89 :: 0x4c :: 0x24 :: 0x10 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx), 5⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x18 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def width (off : Nat) : Nat :=
  (((x86Sites ++ [x86Image.length]).find? (off < ·)).getD off) - off

def fetch (base : Address) (off : Nat) (s : Cpu) : Option Instr :=
  decode <| (List.range (width off)).map (fun i => UInt8.ofBitVec (s.mem.read (addr base (off + i))))

def observe (base : Address) (off : Nat) (s : Cpu) : Event :=
  ⟨addr base off, width off, match off with
    | 4 => [(.read, s.regs.rsi, 8)]
    | 10 => [(.write, s.regs.rsp, 8)]
    | 14 => [(.write, s.regs.rsp + 8, 8)]
    | 19 => [(.read, s.regs.rsp + 8, 8)]
    | 24 => [(.read, s.regs.rcx + 72, 8)]
    | 33 | 91 => [(.read, s.regs.rsp, 8)]
    | 37 => [(.read, s.regs.rdi + s.regs.rdx, 8)]
    | 41 => [(.write, s.regs.rcx + 72, 8)]
    | 45 | 98 => [(.write, s.regs.rsp + 16, 8)]
    | 55 | 108 => [(.write, s.regs.rsp - 8, 8)]
    | 62 => [(.write, s.regs.rcx + 80, 8)]
    | 70 => [(.write, s.regs.rcx + 128, 8)]
    | 81 => [(.read, s.regs.rcx + 48, 8)]
    | 119 => [(.read, s.regs.rsp, 8)]
    | _ => []⟩

inductive Steps (wrapper callee : Address) : List Event → Cpu → Cpu → Prop where
  | stop (s : Cpu) : Steps wrapper callee [] s s
  | wrapper {s t : Cpu} {off : Nat} {i : Instr} {events : List Event}
      (site : off ∈ x86Sites) (pc : s.rip = addr wrapper off)
      (live : s.ms = none) (loaded : fetch wrapper off s = some i)
      (tail : Steps wrapper callee events (step i s) t) :
      Steps wrapper callee (observe wrapper off s :: events) s t
  | callee {s t : Cpu} {off : Nat} {i : Instr} {events : List Event}
      (site : off ∈ Quic.HeapFree.X86_64.sites) (pc : s.rip = addr callee off)
      (live : s.ms = none) (loaded : Quic.HeapFree.X86_64.fetch callee s = some i)
      (tail : Steps wrapper callee events (step i s) t) :
      Steps wrapper callee (Quic.HeapFree.X86_64.observe callee off s :: events) s t

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

structure Invocation (os : OS) where
  initial : Cpu
  caller : Load os.profile
  callee : Load os.profile
  extent : Nat
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop
  input : Input (bytes initial.mem)
    ⟨caller.actualEntry, callee.actualEntry, initial.regs.rdi, initial.regs.rsi,
      initial.regs.rsp, initial.mem.readSize .q initial.regs.rsp, extent⟩

def buffers {os : OS} (a : Invocation os) : Buffers :=
  let s := a.initial
  ⟨a.caller.actualEntry, a.callee.actualEntry, s.regs.rdi, s.regs.rsi,
    s.regs.rsp, s.mem.readSize .q s.regs.rsp, a.extent⟩

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  pc : a.initial.rip = load.actualEntry
  live : a.initial.ms = none
  link : releaseLoad load a.callee
  incoming : callerBinding load (buffers a) a.initial.mem.read
  returning : (buffers a).ret = continuation load
  wrapperImage : readsImage a.initial.mem.read load.actualEntry x86Image
  calleeImage : Quic.HeapFree.X86_64.HasImage a.callee.actualEntry a.initial.mem
  geometry : Geometry os.profile (buffers a)
  stackAligned : a.initial.regs.rsp.toNat % 16 = 8
  directionClear : a.initial.flags.df = false
  codeExecutable : ∀ v, ((buffers a).code os.profile).Contains v ∨
    ((buffers a).callee os.profile).Contains v → a.executable v ∧ canonical v = true
  canonicalReceive : canonical (load.actualEntry + 128) = true
  canonicalReturn : canonical (continuation load) = true
  readable : ∀ v, (buffers a).stateRegion.Contains v ∨ (buffers a).offsetRegion.Contains v ∨
    ((buffers a).stackRead os.profile).Contains v → a.readable v ∧ canonical v = true
  writable : ∀ v, (buffers a).stateRegion.Contains v ∨
    ((buffers a).stackWrite os.profile).Contains v → a.writable v ∧ canonical v = true

end Quic.StreamDrop.X86_64
