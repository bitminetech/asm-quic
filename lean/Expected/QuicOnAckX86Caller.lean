import X86.Semantics

namespace Quic.OnAck.X86_64.Caller

open X86

inductive CallerLink where
  | initial
  | retirementRebound

def CallerLink.distance : CallerLink → Val
  | .initial => 15406#64
  | .retirementRebound => 15502#64

def CallerLink.callBytes : CallerLink → List UInt8
  | .initial => [0xe8, 0xd2, 0xc3, 0xff, 0xff]
  | .retirementRebound => [0xe8, 0x72, 0xc3, 0xff, 0xff]

-- The accepted x86-64 parser tail is byte-identical in the linked Linux,
-- macOS and Windows profiles. The first instruction constructs the request.
def image (link : CallerLink := .initial) : List UInt8 :=
  [0x48, 0x8d, 0x74, 0x24, 0x70,
   0x48, 0x89, 0xd8,
   0x4c, 0x29, 0xf8,
   0x48, 0x89, 0x06,
   0x4c, 0x89, 0x6e, 0x08,
   0x48, 0x8b, 0x44, 0x24, 0x18,
   0x48, 0x89, 0x46, 0x10,
   0x49, 0x8b, 0x46, 0x58,
   0x48, 0x89, 0x46, 0x18,
   0x4c, 0x89, 0xff,
   0x48, 0x8b, 0x14, 0x24] ++ link.callBytes

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x70 :: _ => some ⟨.lea .q .rsi {base := some .rsp, disp := 112}, 5⟩
  | 0x48 :: 0x89 :: 0xd8 :: _ => some ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩
  | 0x4c :: 0x29 :: 0xf8 :: _ => some ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
  | 0x48 :: 0x89 :: 0x06 :: _ => some ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
  | 0x4c :: 0x89 :: 0x6e :: 0x08 :: _ => some ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .r13), 4⟩
  | 0x48 :: 0x8b :: 0x44 :: 0x24 :: 0x18 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩
  | 0x48 :: 0x89 :: 0x46 :: 0x10 :: _ => some ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax), 4⟩
  | 0x49 :: 0x8b :: 0x46 :: 0x58 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 88}), 4⟩
  | 0x48 :: 0x89 :: 0x46 :: 0x18 :: _ => some ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rax), 4⟩
  | 0x4c :: 0x89 :: 0xff :: _ => some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | 0x48 :: 0x8b :: 0x14 :: 0x24 :: _ => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩
  | 0xe8 :: 0xd2 :: 0xc3 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-15406#64)), 5⟩
  | 0xe8 :: 0x72 :: 0xc3 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-15502#64)), 5⟩
  | _ => none

def memoryImage (base : Val) (m : Mem) : List UInt8 :=
  (List.range image.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

abbrev Event := Val × Option (Val × Nat) × Option (Val × Nat)

def observe (i : Instr) (s : Cpu) : Event :=
  let next := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mov .q _ (.mem ea) => (s.rip, some (ea.addr s next, 8), none)
  | .mov .q (.mem ea) _ => (s.rip, none, some (ea.addr s next, 8))
  | .call _ => (s.rip, none, some (s.regs.rsp - 8#64, 8))
  | _ => (s.rip, none, none)

inductive Fetched (base : Val) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s t : Cpu} {i : Instr} {events : List Event}
      (running : s.ms = none) (decoded : fetch base s = some i)
      (rest : Fetched base (step i s) events t) : Fetched base s (observe i s :: events) t

def request (s : Cpu) : Val := s.regs.rsp + 112#64
def packedOffset (s : Cpu) : Val := s.regs.rbx - s.regs.r15
def packedCount (s : Cpu) : Val := s.mem.readSize .q (s.regs.rsp + 24#64)
def packedDelay (s : Cpu) : Val := s.mem.readSize .q (s.regs.r14 + 88#64)
def packedRanges (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def request0 (s : Cpu) : Mem := s.mem.writeSize .q (request s) (packedOffset s)
def request1 (s : Cpu) : Mem := (request0 s).writeSize .q (request s + 8#64) s.regs.r13
def request2 (s : Cpu) : Mem := (request1 s).writeSize .q (request s + 16#64) (packedCount s)
def request3 (s : Cpu) : Mem := (request2 s).writeSize .q (request s + 24#64) (packedDelay s)

structure CallerMemory (base : Val) (s : Cpu) (link : CallerLink := .initial) : Prop where
  code : ∀ m ∈ [s.mem, request0 s, request1 s, request2 s, request3 s], memoryImage base m = image link
  count : (request1 s).readSize .q (s.regs.rsp + 24#64) = packedCount s
  delay : (request2 s).readSize .q (s.regs.r14 + 88#64) = packedDelay s
  ranges : (request3 s).readSize .q s.regs.rsp = packedRanges s

def CallerExpectedFor (link : CallerLink) : Prop :=
  ∀ (base target : Val) (s : Cpu), s.ms = none → s.rip = base → CallerMemory base s link →
    base + 47#64 - link.distance = target → canonical target = true →
    ∃ t events, Fetched base s events t ∧ t.ms = none ∧ t.rip = target ∧
      t.mem = (request3 s).writeSize .q (s.regs.rsp - 8#64) (base + 47#64) ∧
      t.regs = {s.regs with
        rsp := s.regs.rsp - 8#64
        rdi := s.regs.r15
        rsi := request s
        rdx := packedRanges s
        rax := packedDelay s} ∧ events.length = 12

def CallerExpected : Prop := CallerExpectedFor .initial
def ReboundCallerExpected : Prop := CallerExpectedFor .retirementRebound

end Quic.OnAck.X86_64.Caller
