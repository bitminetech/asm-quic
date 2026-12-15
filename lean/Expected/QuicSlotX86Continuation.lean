import Expected.QuicSlotX86Integration

namespace Quic.Slot.X86_64

open X86 Quic.Put24.Contract

def decodeContinuation : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xc4 :: 0x08 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def continuationImage (base : Word) (mem : Mem) : List UInt8 :=
  (List.range 5).map (fun off => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 off)))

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
  returnPC : canonical (s.mem.readSize .q (s.regs.rsp + 8)) = true

def ContinueMachineExpected : Prop := ∀ (p : Profile) (load : Load p) site s,
  (p = .linuxX86 ∨ p = .windowsX86 ∨ p = .macosX86) → ContinueEntry load site s →
  let base := load.actualCall + 5
  let ret := s.regs.rsp + 8
  let idle := fun (i : Word) => (base + i, none, none)
  ∃ trace t, Continued base s trace t ∧
    trace = [idle 0, (base + 4, some (ret, 8), none)] ∧
    t.mem = s.mem ∧ t.rip = s.mem.readSize .q ret ∧ t.ms = none ∧
    t.regs.rsp = ret + 8 ∧ t.regs.rax = s.regs.rax ∧
    ∀ r, r ≠ .rsp → t.regs.get r = s.regs.get r

end Quic.Slot.X86_64
