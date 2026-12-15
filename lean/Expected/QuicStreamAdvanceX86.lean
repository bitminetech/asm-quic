import Expected.QuicStreamDropRxX86
import Expected.QuicStreamAdvanceContract
import Expected.QuicHeapFreeX86

namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xec :: 0x28 :: _ =>
    some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | 0x48 :: 0x8b :: 0x06 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 0x48 :: 0x01 :: 0xf8 :: _ =>
    some ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
  | 0x48 :: 0x89 :: 0x3c :: 0x24 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x08 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
  | 0x48 :: 0x8b :: 0x4c :: 0x24 :: 0x08 :: _ =>
    some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩
  | 0x80 :: 0xb9 :: 0xc8 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.bin .cmp .b (.mem {base := some .rcx, disp := 200}) (.imm 0), 7⟩
  | 0x74 :: 0x42 :: _ =>
    some ⟨.jcc .e 66, 2⟩
  | 0x48 :: 0x8b :: 0x41 :: 0x70 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 112}), 4⟩
  | 0x48 :: 0x3b :: 0x81 :: 0xd0 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx, disp := 208}), 7⟩
  | 0x72 :: 0x35 :: _ =>
    some ⟨.jcc .b 53, 2⟩
  | 0x48 :: 0x8b :: 0x91 :: 0xd8 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 216}), 7⟩
  | 0x48 :: 0x39 :: 0xd0 :: _ =>
    some ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩
  | 0x48 :: 0x0f :: 0x42 :: 0xc2 :: _ =>
    some ⟨.cmov .b .q .rax (.reg .rdx), 4⟩
  | 0x48 :: 0x89 :: 0x41 :: 0x70 :: _ =>
    some ⟨.mov .q (.mem {base := some .rcx, disp := 112}) (.reg .rax), 4⟩
  | 0x48 :: 0x8d :: 0xb9 :: 0xc8 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.lea .q .rdi {base := some .rcx, disp := 200}, 7⟩
  | 0x31 :: 0xc0 :: _ =>
    some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x10 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: 0x18 :: 0x06 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 6), 9⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x10 :: _ =>
    some ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩
  | 0xe8 :: 0x2f :: 0x02 :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 559), 5⟩
  | 0xeb :: 0xb0 :: _ =>
    some ⟨.jmp (.rel (-80)), 2⟩
  | 0x48 :: 0x8b :: 0x51 :: 0x48 :: _ =>
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 72}), 4⟩
  | 0x48 :: 0x85 :: 0xd2 :: _ =>
    some ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 0x74 :: 0x39 :: _ =>
    some ⟨.jcc .e 57, 2⟩
  | 0x48 :: 0x8b :: 0x3c :: 0x24 :: _ =>
    some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩
  | 0x48 :: 0x8b :: 0x44 :: 0x17 :: 0x08 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rdx, disp := 8}), 5⟩
  | 0x48 :: 0x03 :: 0x41 :: 0x58 :: _ =>
    some ⟨.bin .add .q (.reg .rax) (.mem {base := some .rcx, disp := 88}), 4⟩
  | 0x48 :: 0x3b :: 0x41 :: 0x70 :: _ =>
    some ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx, disp := 112}), 4⟩
  | 0x77 :: 0x26 :: _ =>
    some ⟨.jcc .a 38, 2⟩
  | 0x48 :: 0x89 :: 0x41 :: 0x58 :: _ =>
    some ⟨.mov .q (.mem {base := some .rcx, disp := 88}) (.reg .rax), 4⟩
  | 0x48 :: 0x8b :: 0x04 :: 0x17 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rdx}), 4⟩
  | 0x48 :: 0x89 :: 0x41 :: 0x48 :: _ =>
    some ⟨.mov .q (.mem {base := some .rcx, disp := 72}) (.reg .rax), 4⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ =>
    some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x75 :: 0x04 :: _ =>
    some ⟨.jcc .ne 4, 2⟩
  | 0x48 :: 0x89 :: 0x41 :: 0x50 :: _ =>
    some ⟨.mov .q (.mem {base := some .rcx, disp := 80}) (.reg .rax), 4⟩
  | 0x48 :: 0x89 :: 0x54 :: 0x24 :: 0x10 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩
  | 0xe8 :: 0xd8 :: 0x41 :: 0xff :: 0xff :: _ =>
    some ⟨.call (.rel (-48680)), 5⟩
  | 0xeb :: 0xb9 :: _ =>
    some ⟨.jmp (.rel (-71)), 2⟩
  | 0x48 :: 0x83 :: 0xb9 :: 0xc8 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.bin .cmp .q (.mem {base := some .rcx, disp := 200}) (.imm 0), 8⟩
  | 0x79 :: 0x0f :: _ =>
    some ⟨.jcc .ns 15, 2⟩
  | 0x48 :: 0x3b :: 0x41 :: 0x60 :: _ =>
    some ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx, disp := 96}), 4⟩
  | 0x72 :: 0x05 :: _ =>
    some ⟨.jcc .b 5, 2⟩
  | 0x48 :: 0x83 :: 0x49 :: 0x30 :: 0x40 :: _ =>
    some ⟨.bin .or .q (.mem {base := some .rcx, disp := 48}) (.imm 64), 5⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x28 :: _ =>
    some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
  | 0xc3 :: _ =>
    some ⟨.ret, 1⟩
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
    | 24 => [(.read, s.regs.rcx + 200, 1)]
    | 33 => [(.read, s.regs.rcx + 112, 8)]
    | 37 => [(.read, s.regs.rcx + 208, 8)]
    | 46 => [(.read, s.regs.rcx + 216, 8)]
    | 60 => [(.write, s.regs.rcx + 112, 8)]
    | 73 => [(.write, s.regs.rsp + 16, 8)]
    | 78 => [(.write, s.regs.rsp + 24, 8)]
    | 92 => [(.write, s.regs.rsp - 8, 8)]
    | 99 => [(.read, s.regs.rsp + 8, 8)]
    | 104 => [(.read, s.regs.rcx + 72, 8)]
    | 113 => [(.read, s.regs.rsp, 8)]
    | 117 => [(.read, s.regs.rdi + s.regs.rdx + 8, 8)]
    | 122 => [(.read, s.regs.rcx + 88, 8)]
    | 126 => [(.read, s.regs.rcx + 112, 8)]
    | 132 => [(.write, s.regs.rcx + 88, 8)]
    | 136 => [(.read, s.regs.rdi + s.regs.rdx, 8)]
    | 140 => [(.write, s.regs.rcx + 72, 8)]
    | 149 => [(.write, s.regs.rcx + 80, 8)]
    | 153 => [(.write, s.regs.rsp + 16, 8)]
    | 163 => [(.write, s.regs.rsp - 8, 8)]
    | 170 => [(.read, s.regs.rcx + 200, 8)]
    | 180 => [(.read, s.regs.rcx + 112, 8)]
    | 184 => [(.read, s.regs.rcx + 96, 8)]
    | 190 => [(.read, s.regs.rcx + 48, 8), (.write, s.regs.rcx + 48, 8)]
    | 201 => [(.read, s.regs.rsp, 8)]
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

abbrev OS := Quic.StreamDropRx.X86_64.OS
abbrev OS.profile : OS → Profile := Quic.StreamDropRx.X86_64.OS.profile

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
  removeExecutable : ∀ v, ((buffers a).removal os.profile).Contains v → a.executable v ∧ canonical v = true
  canonicalReturn : canonical (continuation load) = true
  readable : ∀ v, (buffers a).stateRegion.Contains v ∨ (buffers a).offsetRegion.Contains v ∨
    ((buffers a).stackRead os.profile).Contains v → a.readable v ∧ canonical v = true
  writable : ∀ v, (buffers a).stateRegion.Contains v ∨
    ((buffers a).stackWrite os.profile).Contains v → a.writable v ∧ canonical v = true

end Quic.StreamAdvance.X86_64
