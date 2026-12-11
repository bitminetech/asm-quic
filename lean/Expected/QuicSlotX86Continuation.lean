import Expected.QuicSlotX86Integration

namespace Quic.Slot.X86_64

open X86 Quic.Put24.Contract

def decodeContinuation : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x44 :: 0x24 :: 0x10 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x74 :: 0x03 :: _ => some ⟨.jcc .e 3, 2⟩
  | 0x4c :: 0x01 :: 0xf8 :: _ => some ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x18 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def continuationImage (base : Word) (mem : Mem) : List UInt8 :=
  (List.range 18).map (fun off => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 off)))

def fetchContinuation (base : Word) (s : Cpu) : Option Instr :=
  decodeContinuation ((continuationImage base s.mem).drop (s.rip - base).toNat)

inductive Continued (base : Word) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Continued base s [] s
  | next {s t : Cpu} {i : Instr} {events : List Observation}
      (live : s.ms = none) (fetched : fetchContinuation base s = some i)
      (tail : Continued base (step i s) events t) :
      Continued base s (observe s i :: events) t

structure ContinueEntry (load : Load p) (site : Registered.Site) (s : Cpu) : Prop where
  member : site ∈ Registered.incoming p
  pc : s.rip = load.actualCall + 5
  live : s.ms = none
  loaded : continuationImage (load.actualCall + 5) s.mem = site.continuation
  skip : canonical (load.actualCall + 5 + 13) = true
  returnPC : canonical (s.mem.readSize .q (s.regs.rsp + 24)) = true

def ContinueMachineExpected : Prop := ∀ (p : Profile) (load : Load p) site s,
  (p = .linuxX86 ∨ p = .windowsX86 ∨ p = .macosX86) → ContinueEntry load site s →
  let base := load.actualCall + 5
  let output := s.regs.rsp + 16
  let offset := s.mem.readSize .q output
  let ret := s.regs.rsp + 24
  let idle := fun (i : Word) => (base + i, none, none)
  ∃ trace t, Continued base s trace t ∧
    trace = [(base, some (output, 8), none), idle 5, idle 8] ++
      (if offset = 0 then [] else [idle 10]) ++ [idle 13, (base + 17, some (ret, 8), none)] ∧
    t.mem = s.mem ∧ t.rip = s.mem.readSize .q ret ∧ t.ms = none ∧
    t.regs.rsp = ret + 8 ∧ t.regs.rax = pointer s.regs.r15 offset ∧
    ∀ r, r ≠ .rax → r ≠ .rsp → t.regs.get r = s.regs.get r

end Quic.Slot.X86_64
