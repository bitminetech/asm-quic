import Expected.QuicStreamFindImages
import X86.Semantics

namespace Quic.StreamFind.X86_64

open X86

def decode : List UInt8 → Option Instr
  | 0x4c :: 0x8b :: 0x87 :: 0xa0 :: 0x03 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 928}), 7⟩
  | 0x48 :: 0x8b :: 0x06 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 0x48 :: 0x8b :: 0x12 :: _ =>
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}), 3⟩
  | 0x48 :: 0x83 :: 0xf8 :: 0xff :: _ =>
    some ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
  | 0x74 :: 0x1a :: _ => some ⟨.jcc .e 26, 2⟩
  | 0x48 :: 0x69 :: 0xc0 :: 0x60 :: 0x01 :: 0x00 :: 0x00 :: _ =>
    some ⟨.imulr .q .rax (.reg .rax) (some 352), 7⟩
  | 0x4c :: 0x01 :: 0xc0 :: _ => some ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩
  | 0x4c :: 0x8d :: 0x0c :: 0x07 :: _ =>
    some ⟨.lea .q .r9 {base := some .rdi, index := some .rax}, 4⟩
  | 0x49 :: 0x39 :: 0x51 :: 0x20 :: _ =>
    some ⟨.bin .cmp .q (.mem {base := some .r9, disp := 32}) (.reg .rdx), 4⟩
  | 0x74 :: 0x06 :: _ => some ⟨.jcc .e 6, 2⟩
  | 0x49 :: 0x8b :: 0x41 :: 0x18 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := 24}), 4⟩
  | 0xeb :: 0xe0 :: _ => some ⟨.jmp (.rel (-32)), 2⟩
  | 0x48 :: 0x89 :: 0x01 :: _ =>
    some ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def imageInMemory (entry : Val) (memory : Mem) : List UInt8 :=
  (List.range 51).map (fun i => UInt8.ofBitVec (memory.read (entry + BitVec.ofNat 64 i)))

def fetch (entry : Val) (s : Cpu) : Option Instr :=
  decode ((imageInMemory entry s.mem).drop ((s.rip - entry).toNat))

def observe (s : Cpu) (i : Instr) :
    Val × Option (Val × Nat) × Option (Val × Nat) :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip,
    match i.op with
    | .mov size _ (.mem ea) | .bin .cmp size (.mem ea) _ => some (ea.addr s next, size.bytes)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov size (.mem ea) _ => some (ea.addr s next, size.bytes)
    | _ => none)

abbrev Event := Val × Option (Val × Nat) × Option (Val × Nat)

/-- The execution can stop between blocks while composing a complete call.
    Every taken step checks bytes at the physical instruction address. -/
inductive Fetched (entry : Val) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Fetched entry s [] s
  | step {s t : Cpu} {i : Instr} {tail : List Event}
      (live : s.ms = none) (loaded : fetch entry s = some i)
      (rest : Fetched entry (X86.step i s) tail t) :
      Fetched entry s (observe s i :: tail) t

def reads (events : List Event) : List (Val × Nat) :=
  events.flatMap fun e => e.2.1.toList

def writes (events : List Event) : List (Val × Nat) :=
  events.flatMap fun e => e.2.2.toList

def Executed (entry : Val) (s : Cpu) (offsets : List Nat) (t : Cpu)
    (readWords writtenWords : List (Val × Nat)) : Prop :=
  ∃ events, Fetched entry s events t ∧
    events.map Prod.fst = offsets.map (fun n => entry + BitVec.ofNat 64 n) ∧
    reads events = readWords ∧ writes events = writtenWords

/-- Completion stops on the first arrival at the supplied continuation. -/
def Complete (entry resume : Val) (s : Cpu) (events : List Event) (t : Cpu) : Prop :=
  Fetched entry s events t ∧ t.rip = resume ∧ ∀ event ∈ events, event.1 ≠ resume

def saved (s : Cpu) := [s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15]
def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

end Quic.StreamFind.X86_64
