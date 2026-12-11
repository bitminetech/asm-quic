import Expected.QuicConnDrainContract
import Expected.QuicCloseTimerX86_64Baseline

namespace Quic.ConnDrain.X86_64

open X86
open Quic.PTOPeriodUncapped (apart extent connectionSize)
open Quic.PTOPeriodUncapped.X86_64 (address)
abbrev Event := Quic.CloseTimer.Registered.Event

def image (short : Bool) : List UInt8 :=
  [0x48, 0x8b, 0x47, 0x08, 0x48, 0x83, 0xf8, 0x04, 0x73, if short then 0x29 else 0x2c,
   0x48, 0x83, 0xf8, 0x03, 0x74, 0x07, 0x48, 0x8b, 0x02, 0x48, 0x89, 0x47, 0x50,
   0x48, 0xc7, 0x47, 0x08, 0x04, 0, 0, 0, 0x48, 0x8b, 0x47, 0x48, 0x48, 0x83, 0xc8, 0x04,
   0x48, 0x25, 0xff, 0xfd, 0xff, 0xff, 0x48, 0x89, 0x47, 0x48] ++
  (if short then [0xeb, 0x2d] else [0xe9, 0x2a, 0, 0, 0]) ++ [0x31, 0xc0, 0xc3]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x47 :: 0x08 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩
  | 0x48 :: 0x83 :: 0xf8 :: 0x04 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.imm 4), 4⟩
  | 0x73 :: 0x29 :: _ => some ⟨.jcc .ae 41, 2⟩
  | 0x73 :: 0x2c :: _ => some ⟨.jcc .ae 44, 2⟩
  | 0x48 :: 0x83 :: 0xf8 :: 0x03 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.imm 3), 4⟩
  | 0x74 :: 0x07 :: _ => some ⟨.jcc .e 7, 2⟩
  | 0x48 :: 0x8b :: 0x02 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩
  | 0x48 :: 0x89 :: 0x47 :: 0x50 :: _ => some ⟨.mov .q (.mem {base := some .rdi, disp := 80}) (.reg .rax), 4⟩
  | 0x48 :: 0xc7 :: 0x47 :: 0x08 :: 0x04 :: 0 :: 0 :: 0 :: _ =>
      some ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.imm 4), 8⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x48 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 72}), 4⟩
  | 0x48 :: 0x83 :: 0xc8 :: 0x04 :: _ => some ⟨.bin .or .q (.reg .rax) (.imm 4), 4⟩
  | 0x48 :: 0x25 :: 0xff :: 0xfd :: 0xff :: 0xff :: _ => some ⟨.bin .and .q (.reg .rax) (.imm (-513)), 6⟩
  | 0x48 :: 0x89 :: 0x47 :: 0x48 :: _ => some ⟨.mov .q (.mem {base := some .rdi, disp := 72}) (.reg .rax), 4⟩
  | 0xeb :: 0x2d :: _ => some ⟨.jmp (.rel 45), 2⟩
  | 0xe9 :: 0x2a :: 0 :: 0 :: 0 :: _ => some ⟨.jmp (.rel 42), 5⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def memoryImage (short : Bool) (base : Word) (mem : Mem) : List UInt8 :=
  (List.range (image short).length).map (fun i => UInt8.ofBitVec (mem.read (address base i)))

def fetch (short : Bool) (base : Word) (s : Cpu) : Option Instr :=
  decode ((memoryImage short base s.mem).drop ((s.rip - base).toNat))

def observe (s : Cpu) (i : Instr) : Event :=
  Quic.CloseTimer.Registered.embed (Quic.CloseTimer.X86_64.observe i s)

inductive Fetched (short : Bool) (base : Word) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Fetched short base s [] s
  | next {s t : Cpu} {i : Instr} {tr : List Event} (alive : s.ms = none)
      (decoded : fetch short base s = some i) (tail : Fetched short base (step i s) tr t) :
      Fetched short base s (observe s i :: tr) t

def timerBase (base : Word) : Word := base + 96

def lifecycle (s : Cpu) : Word := s.mem.readSize .q (s.regs.rdi + stateOffset)

def flags (s : Cpu) : Word := s.mem.readSize .q (s.regs.rdi + flagsOffset)

def prefixStores (s : Cpu) : List (Word × Word) :=
  (if lifecycle s = 3 then [] else [(s.regs.rdi + errorOffset, s.mem.readSize .q s.regs.rdx)]) ++
  [(s.regs.rdi + stateOffset, 4), (s.regs.rdi + flagsOffset, (flags s ||| 4) &&& ~~~512)]

def applyStores (mem : Mem) (stores : List (Word × Word)) : Mem :=
  stores.foldl (fun m (a, v) => m.writeSize .q a v) mem

def plain (base : Word) (off : Nat) : Event := (address base off, [], [])

def frontTrace (short : Bool) (base : Word) (s : Cpu) : List Event :=
  [(address base 0, [(s.regs.rdi + stateOffset, 8)], []), plain base 4, plain base 8] ++
  (if 4 ≤ (lifecycle s).toNat then
    let n := if short then 51 else 54
    [plain base n, (address base (n + 2), [(s.regs.rsp, 8)], [])]
  else [plain base 10, plain base 14] ++
    (if lifecycle s = 3 then [] else
      [(address base 16, [(s.regs.rdx, 8)], []), (address base 19, [], [(s.regs.rdi + errorOffset, 8)])]) ++
    [(address base 23, [], [(s.regs.rdi + stateOffset, 8)]),
     (address base 31, [(s.regs.rdi + flagsOffset, 8)], []), plain base 35, plain base 39,
     (address base 45, [], [(s.regs.rdi + flagsOffset, 8)]), plain base 49])

structure Entry (short : Bool) (base : Word) (s : Cpu)
    (readable writable executable : Word → Prop) : Prop where
  loadedImage : memoryImage short base s.mem = image short
  ip : s.rip = base
  timer : Quic.CloseTimer.X86_64.Entry (timerBase base) {s with rip := timerBase base}
    readable writable executable
  codeExtent : base.toNat + (image short).length ≤ 2^64
  codeExec : ∀ i, i < (image short).length → executable (address base i)
  codeCanonical : ∀ i, i < (image short).length → canonical (address base i) = true
  codeConn : apart base (image short).length s.regs.rdi connectionSize
  errorExtent : extent s.regs.rdx 8
  errorConn : apart s.regs.rdx 8 s.regs.rdi connectionSize
  errorClock : apart s.regs.rdx 8 s.regs.rsi 8
  errorStack : apart s.regs.rdx 8 (Quic.CloseTimer.X86_64.stackBase s) 56
  connAlign : s.regs.rdi.toNat % 8 = 0
  clockAlign : s.regs.rsi.toNat % 8 = 0
  errorAlign : s.regs.rdx.toNat % 8 = 0
  errorCanonical : canonical s.regs.rdx = true
  errorRead : ∀ i < 8, readable (address s.regs.rdx i)
  connRead : ∀ off ∈ [stateOffset, flagsOffset],
    canonical (s.regs.rdi + off) = true ∧ ∀ i < 8, readable (address (s.regs.rdi + off) i)
  connWrite : ∀ off ∈ [stateOffset, flagsOffset, errorOffset],
    canonical (s.regs.rdi + off) = true ∧ ∀ i < 8, writable (address (s.regs.rdi + off) i)

def Saved (s t : Cpu) : Prop :=
  t.ms = none ∧ Quic.PTOPeriodUncapped.X86_64.nonvolatile t = Quic.PTOPeriodUncapped.X86_64.nonvolatile s ∧
  Quic.PTOPeriodUncapped.X86_64.ambient t = Quic.PTOPeriodUncapped.X86_64.ambient s

def PrefixExpected : Prop :=
  ∀ short base s r w x, Entry short base s r w x →
    ∃ t, Fetched short base s (frontTrace short base s) t ∧ Saved s t ∧
      if 4 ≤ (lifecycle s).toNat then
        t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rax = 0 ∧
        t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = s.mem
      else
        t.rip = timerBase base ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧
        t.regs.rsp = s.regs.rsp ∧ t.flags.df = s.flags.df ∧ t.mem = applyStores s.mem (prefixStores s)

end Quic.ConnDrain.X86_64
