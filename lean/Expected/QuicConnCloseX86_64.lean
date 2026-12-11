import Expected.QuicConnCloseContract
import Expected.QuicCloseTimerX86_64Baseline

namespace Quic.ConnClose.X86_64

open X86
open Quic.PTOPeriodUncapped (apart extent connectionSize)
open Quic.PTOPeriodUncapped.X86_64 (address)
abbrev Event := Quic.CloseTimer.Registered.Event

def image : List UInt8 :=
  [0x48, 0x83, 0x7f, 0x08, 0x03, 0x73, 0x30, 0x48, 0x8b, 0x02, 0x48, 0x89, 0x47, 0x50,
   0x48, 0x83, 0x7f, 0x58, 0x00, 0x75, 0x07, 0x48, 0x8b, 0x01, 0x48, 0x89, 0x47, 0x58,
   0x48, 0xc7, 0x47, 0x08, 0x03, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x47, 0x48, 0x48, 0x0d,
   0x04, 0x02, 0x00, 0x00, 0x48, 0x89, 0x47, 0x48, 0xe9, 0x89, 0x00, 0x00, 0x00, 0x31,
   0xc0, 0xc3]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0x7f :: 0x08 :: 0x03 :: _ =>
      some ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 8}) (.imm 3), 5⟩
  | 0x73 :: 0x30 :: _ =>
      some ⟨.jcc .ae 48, 2⟩
  | 0x48 :: 0x8b :: 0x02 :: _ =>
      some ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩
  | 0x48 :: 0x89 :: 0x47 :: 0x50 :: _ =>
      some ⟨.mov .q (.mem {base := some .rdi, disp := 80}) (.reg .rax), 4⟩
  | 0x48 :: 0x83 :: 0x7f :: 0x58 :: 0x00 :: _ =>
      some ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 88}) (.imm 0), 5⟩
  | 0x75 :: 0x07 :: _ =>
      some ⟨.jcc .ne 7, 2⟩
  | 0x48 :: 0x8b :: 0x01 :: _ =>
      some ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩
  | 0x48 :: 0x89 :: 0x47 :: 0x58 :: _ =>
      some ⟨.mov .q (.mem {base := some .rdi, disp := 88}) (.reg .rax), 4⟩
  | 0x48 :: 0xc7 :: 0x47 :: 0x08 :: 0x03 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.imm 3), 8⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x48 :: _ =>
      some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 72}), 4⟩
  | 0x48 :: 0x0d :: 0x04 :: 0x02 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .or .q (.reg .rax) (.imm 516), 6⟩
  | 0x48 :: 0x89 :: 0x47 :: 0x48 :: _ =>
      some ⟨.mov .q (.mem {base := some .rdi, disp := 72}) (.reg .rax), 4⟩
  | 0xe9 :: 0x89 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.jmp (.rel 137), 5⟩
  | 0x31 :: 0xc0 :: _ =>
      some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ =>
      some ⟨.ret, 1⟩
  | _ => none

def memoryImage (base : Word) (mem : Mem) : List UInt8 :=
  (List.range image.length).map (fun i => UInt8.ofBitVec (mem.read (address base i)))

def fetch (base : Word) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

def observe (s : Cpu) (i : Instr) : Event :=
  match i.op with
  | .bin .cmp .q (.mem ea) (.imm _) => (s.rip, [(ea.addr s (s.rip + BitVec.ofNat 64 i.len), 8)], [])
  | _ => Quic.CloseTimer.Registered.embed (Quic.CloseTimer.X86_64.observe i s)

inductive Fetched (base : Word) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s t : Cpu} {i : Instr} {tr : List Event} (alive : s.ms = none)
      (decoded : fetch base s = some i) (tail : Fetched base (step i s) tr t) :
      Fetched base s (observe s i :: tr) t

def timerBase (base : Word) : Word := base + 192

def lifecycle (s : Cpu) : Word := s.mem.readSize .q (s.regs.rdi + stateOffset)

def flags (s : Cpu) : Word := s.mem.readSize .q (s.regs.rdi + flagsOffset)

def priorReason (s : Cpu) : Word := s.mem.readSize .q (s.regs.rdi + reasonOffset)

def errorStores (s : Cpu) : List (Word × Word) := [(s.regs.rdi + errorOffset, s.mem.readSize .q s.regs.rdx)]

def reasonStores (s : Cpu) : List (Word × Word) :=
  if priorReason s = 0#64 then [(s.regs.rdi + reasonOffset, s.mem.readSize .q s.regs.rcx)] else []

def prefixStores (s : Cpu) : List (Word × Word) :=
  errorStores s ++ reasonStores s ++
    [(s.regs.rdi + stateOffset, 3), (s.regs.rdi + flagsOffset, flags s ||| 516)]

def applyStores (mem : Mem) (stores : List (Word × Word)) : Mem :=
  stores.foldl (fun m (a, v) => m.writeSize .q a v) mem

def plain (base : Word) (off : Nat) : Event := (address base off, [], [])

def frontTrace (base : Word) (s : Cpu) : List Event :=
  [(address base 0, [(s.regs.rdi + stateOffset, 8)], []),
     plain base 5] ++
  if 3 ≤ (lifecycle s).toNat then [plain base 55,
     (address base 57, [(s.regs.rsp, 8)], [])]
  else [(address base 7, [(s.regs.rdx, 8)], []),
     (address base 10, [], [(s.regs.rdi + errorOffset, 8)]),
     (address base 14, [(s.regs.rdi + reasonOffset, 8)], []),
     plain base 19] ++
    (if priorReason s = 0#64 then [(address base 21, [(s.regs.rcx, 8)], []),
     (address base 24, [], [(s.regs.rdi + reasonOffset, 8)])] else []) ++
    [(address base 28, [], [(s.regs.rdi + stateOffset, 8)]),
     (address base 36, [(s.regs.rdi + flagsOffset, 8)], []),
     plain base 40,
     (address base 46, [], [(s.regs.rdi + flagsOffset, 8)]),
     plain base 50]

structure Entry (base : Word) (s : Cpu)
    (readable writable executable : Word → Prop) : Prop where
  loadedImage : memoryImage base s.mem = image
  ip : s.rip = base
  timer : Quic.CloseTimer.X86_64.Entry (timerBase base) {s with rip := timerBase base}
    readable writable executable
  codeExtent : base.toNat + image.length ≤ 2^64
  codeExec : ∀ i, i < image.length → executable (address base i)
  codeCanonical : ∀ i, i < image.length → canonical (address base i) = true
  codeConn : apart base image.length s.regs.rdi connectionSize
  errorExtent : extent s.regs.rdx 8
  errorConn : apart s.regs.rdx 8 s.regs.rdi connectionSize
  errorClock : apart s.regs.rdx 8 s.regs.rsi 8
  errorStack : apart s.regs.rdx 8 (Quic.CloseTimer.X86_64.stackBase s) 56
  reasonExtent : extent s.regs.rcx 8
  reasonConn : apart s.regs.rcx 8 s.regs.rdi connectionSize
  reasonClock : apart s.regs.rcx 8 s.regs.rsi 8
  reasonError : apart s.regs.rcx 8 s.regs.rdx 8
  reasonStack : apart s.regs.rcx 8 (Quic.CloseTimer.X86_64.stackBase s) 56
  reasonAlign : s.regs.rcx.toNat % 8 = 0
  reasonCanonical : canonical s.regs.rcx = true
  reasonRead : ∀ i < 8, readable (address s.regs.rcx i)
  connAlign : s.regs.rdi.toNat % 8 = 0
  clockAlign : s.regs.rsi.toNat % 8 = 0
  errorAlign : s.regs.rdx.toNat % 8 = 0
  errorCanonical : canonical s.regs.rdx = true
  errorRead : ∀ i < 8, readable (address s.regs.rdx i)
  connRead : ∀ off ∈ [stateOffset, flagsOffset, reasonOffset],
    canonical (s.regs.rdi + off) = true ∧ ∀ i < 8, readable (address (s.regs.rdi + off) i)
  connWrite : ∀ off ∈ [stateOffset, flagsOffset, errorOffset, reasonOffset],
    canonical (s.regs.rdi + off) = true ∧ ∀ i < 8, writable (address (s.regs.rdi + off) i)

def Saved (s t : Cpu) : Prop :=
  t.ms = none ∧ Quic.PTOPeriodUncapped.X86_64.nonvolatile t = Quic.PTOPeriodUncapped.X86_64.nonvolatile s ∧
  Quic.PTOPeriodUncapped.X86_64.ambient t = Quic.PTOPeriodUncapped.X86_64.ambient s

def PrefixExpected : Prop :=
  ∀ base s r w x, Entry base s r w x →
    ∃ t, Fetched base s (frontTrace base s) t ∧ Saved s t ∧
      if 3 ≤ (lifecycle s).toNat then
        t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rax = 0 ∧
        t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = s.mem
      else
        t.rip = timerBase base ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧
        t.regs.rsp = s.regs.rsp ∧ t.flags.df = s.flags.df ∧ t.mem = applyStores s.mem (prefixStores s)

end Quic.ConnClose.X86_64
