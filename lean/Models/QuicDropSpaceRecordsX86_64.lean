import X86.Semantics
import Models.QuicDropSpaceRecordsLinked
import Models.QuicRecordAtX86_64
import Models.QuicRingTidyX86_64
import Expected.QuicSpaceX86

namespace Quic.DropSpaceRecords.X86_64

open X86
open Quic.Put24.Contract (Profile)

/-- Instruction addresses and encodings in the linked retirement body. -/
def encodings : List (Nat × List UInt8 × Instr) :=
  [(0x0, [0x53], ⟨.push .q (.reg .rbx), 1⟩),
   (0x1, [0x55], ⟨.push .q (.reg .rbp), 1⟩),
   (0x2, [0x41, 0x54], ⟨.push .q (.reg .r12), 2⟩),
   (0x4, [0x41, 0x55], ⟨.push .q (.reg .r13), 2⟩),
   (0x6, [0x41, 0x56], ⟨.push .q (.reg .r14), 2⟩),
   (0x8, [0x41, 0x57], ⟨.push .q (.reg .r15), 2⟩),
   (0xa, [0x48, 0x83, 0xec, 0x38], ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩),
   (0xe, [0x49, 0x89, 0xff], ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩),
   (0x11, [0x48, 0x8b, 0x1e], ⟨.mov .q (.reg .rbx) (.mem { base := some .rsi }), 3⟩),
   (0x14, [0x4c, 0x01, 0xfb], ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩),
   (0x17, [0x48, 0x8b, 0x6e, 0x08], ⟨.mov .q (.reg .rbp) (.mem { base := some .rsi, disp := 8 }), 4⟩),
   (0x1b, [0x45, 0x31, 0xe4], ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩),
   (0x1e, [0x4c, 0x3b, 0xa3, 0xa8, 0x08, 0x00, 0x00], ⟨.bin .cmp .q (.reg .r12) (.mem { base := some .rbx, disp := 2216 }), 7⟩),
   (0x25, [0x73, 0x7c], ⟨.jcc .ae 124, 2⟩),
   (0x27, [0x4c, 0x89, 0xe7], ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩),
   (0x2a, [0x48, 0x89, 0x7c, 0x24, 0x20], ⟨.mov .q (.mem { base := some .rsp, disp := 32 }) (.reg .rdi), 5⟩),
   (0x2f, [0x48, 0x89, 0xdf], ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩),
   (0x32, [0x48, 0x8d, 0x74, 0x24, 0x20], ⟨.lea .q .rsi { base := some .rsp, disp := 32 }, 5⟩),
   (0x37, [0x48, 0x8d, 0x54, 0x24, 0x28], ⟨.lea .q .rdx { base := some .rsp, disp := 40 }, 5⟩),
   (0x3c, [0xe8, 0xdf, 0xfc, 0xff, 0xff], ⟨.call (.rel (-801)), 5⟩),
   (0x41, [0x48, 0x8b, 0x44, 0x24, 0x28], ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 40 }), 5⟩),
   (0x46, [0x4c, 0x01, 0xf8], ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩),
   (0x49, [0x49, 0xff, 0xc4], ⟨.un .inc .q (.reg .r12), 3⟩),
   (0x4c, [0x4c, 0x8b, 0x68, 0x10], ⟨.mov .q (.reg .r13) (.mem { base := some .rax, disp := 16 }), 4⟩),
   (0x50, [0x49, 0xf7, 0xc5, 0x00, 0x00, 0x00, 0x01], ⟨.bin .test .q (.reg .r13) (.imm 16777216), 7⟩),
   (0x57, [0x74, 0xc5], ⟨.jcc .e (-59), 2⟩),
   (0x59, [0x4c, 0x89, 0xe9], ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩),
   (0x5c, [0x48, 0xc1, 0xe9, 0x10], ⟨.shift .shr .q (.reg .rcx) (.imm8 16), 4⟩),
   (0x60, [0x81, 0xe1, 0xff, 0x00, 0x00, 0x00], ⟨.bin .and .d (.reg .rcx) (.imm 255), 6⟩),
   (0x66, [0x48, 0x39, 0xe9], ⟨.bin .cmp .q (.reg .rcx) (.reg .rbp), 3⟩),
   (0x69, [0x75, 0xb3], ⟨.jcc .ne (-77), 2⟩),
   (0x6b, [0x4c, 0x89, 0xe9], ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩),
   (0x6e, [0x48, 0x81, 0xe1, 0xff, 0xff, 0xff, 0xfe], ⟨.bin .and .q (.reg .rcx) (.imm (-16777217)), 7⟩),
   (0x75, [0x48, 0x89, 0x48, 0x10], ⟨.mov .q (.mem { base := some .rax, disp := 16 }) (.reg .rcx), 4⟩),
   (0x79, [0x4c, 0x89, 0xe9], ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩),
   (0x7c, [0x48, 0xc1, 0xe9, 0x18], ⟨.shift .shr .q (.reg .rcx) (.imm8 24), 4⟩),
   (0x80, [0xf6, 0xc1, 0x04], ⟨.bin .test .b (.reg .rcx) (.imm 4), 3⟩),
   (0x83, [0x74, 0x99], ⟨.jcc .e (-103), 2⟩),
   (0x85, [0x41, 0x0f, 0xb7, 0xcd], ⟨.movx .zero .d .w .rcx (.reg .r13), 4⟩),
   (0x89, [0x48, 0x8b, 0x93, 0xb0, 0x08, 0x00, 0x00], ⟨.mov .q (.reg .rdx) (.mem { base := some .rbx, disp := 2224 }), 7⟩),
   (0x90, [0x48, 0x29, 0xca], ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩),
   (0x93, [0x73, 0x02], ⟨.jcc .ae 2, 2⟩),
   (0x95, [0x31, 0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩),
   (0x97, [0x48, 0x89, 0x93, 0xb0, 0x08, 0x00, 0x00], ⟨.mov .q (.mem { base := some .rbx, disp := 2224 }) (.reg .rdx), 7⟩),
   (0x9e, [0xe9, 0x7b, 0xff, 0xff, 0xff], ⟨.jmp (.rel (-133)), 5⟩),
   (0xa3, [0x48, 0x89, 0xee], ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩),
   (0xa6, [0x48, 0x89, 0x74, 0x24, 0x20], ⟨.mov .q (.mem { base := some .rsp, disp := 32 }) (.reg .rsi), 5⟩),
   (0xab, [0x48, 0x8d, 0x7c, 0x24, 0x20], ⟨.lea .q .rdi { base := some .rsp, disp := 32 }, 5⟩),
   (0xb0, [0x48, 0x8d, 0x74, 0x24, 0x28], ⟨.lea .q .rsi { base := some .rsp, disp := 40 }, 5⟩),
   (0xb5, [0xe8, 0xe6, 0xf4, 0xff, 0xff], ⟨.call (.rel (-2842)), 5⟩),
   (0xba, [0x48, 0x8b, 0x44, 0x24, 0x28], ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 40 }), 5⟩),
   (0xbf, [0x48, 0x8d, 0x04, 0x03], ⟨.lea .q .rax { base := some .rbx, index := some .rax }, 4⟩),
   (0xc3, [0x48, 0xc7, 0x80, 0xe8, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], ⟨.mov .q (.mem { base := some .rax, disp := 488 }) (.imm 0), 11⟩),
   (0xce, [0x48, 0x83, 0xbb, 0xa8, 0x08, 0x00, 0x00, 0x00], ⟨.bin .cmp .q (.mem { base := some .rbx, disp := 2216 }) (.imm 0), 8⟩),
   (0xd6, [0x74, 0x16], ⟨.jcc .e 22, 2⟩),
   (0xd8, [0x48, 0x8d, 0xbb, 0x98, 0x08, 0x00, 0x00], ⟨.lea .q .rdi { base := some .rbx, disp := 2200 }, 7⟩),
   (0xdf, [0x48, 0x8b, 0xb3, 0x90, 0x08, 0x00, 0x00], ⟨.mov .q (.reg .rsi) (.mem { base := some .rbx, disp := 2192 }), 7⟩),
   (0xe6, [0x4c, 0x01, 0xfe], ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩),
   (0xe9, [0xe8, 0xc2, 0xfe, 0xff, 0xff], ⟨.call (.rel (-318)), 5⟩),
   (0xee, [0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   (0xf0, [0x48, 0x83, 0xc4, 0x38], ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩),
   (0xf4, [0x41, 0x5f], ⟨.pop .q (.reg .r15), 2⟩),
   (0xf6, [0x41, 0x5e], ⟨.pop .q (.reg .r14), 2⟩),
   (0xf8, [0x41, 0x5d], ⟨.pop .q (.reg .r13), 2⟩),
   (0xfa, [0x41, 0x5c], ⟨.pop .q (.reg .r12), 2⟩),
   (0xfc, [0x5d], ⟨.pop .q (.reg .rbp), 1⟩),
   (0xfd, [0x5b], ⟨.pop .q (.reg .rbx), 1⟩),
   (0xfe, [0xc3], ⟨.ret, 1⟩)]


def body : List UInt8 := encodings.flatMap fun (_, bytes, _) => bytes

def addr (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 offset

def liveBytes (m : Mem) (a : Val) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => UInt8.ofBitVec (m.read (addr a i)))

def fetchBody (base : Val) (s : Cpu) : Option Instr :=
  match encodings.find? (fun row => row.1 == (s.rip - base).toNat) with
  | none => none
  | some (_, bytes, inst) =>
    if liveBytes s.mem s.rip inst.len == bytes then some inst else none

def relative (p : Profile) (base : Val) (image : Linked.Image) : Val :=
  base - BitVec.ofNat 64 ((Linked.retirement p).entry - image.entry)

private def fetchLeaf (base : Val) (starts : List Nat)
    (decode : Val → Cpu → Option Instr) (s : Cpu) : Option Instr :=
  if (s.rip - base).toNat ∈ starts then decode base s else none

def fetch (p : Profile) (base : Val) (s : Cpu) : Option Instr :=
  (fetchBody base s).orElse fun _ =>
    (fetchLeaf (relative p base (Linked.recordAt p))
      [0, 7, 10, 13, 20, 24, 28, 35, 38, 40] Quic.RecordAt.X86_64.fetch s).orElse fun _ =>
    (fetchLeaf (relative p base (Linked.ringTidy p))
      Quic.RingTidy.X86_64.offsets Quic.RingTidy.X86_64.fetch s).orElse fun _ =>
    fetchLeaf (relative p base (Linked.space p)) [0, 3, 10, 16, 19, 21] Quic.Space.X86_64.fetch s

abbrev Access := Val × Nat × Option (Val × Nat) × Option (Val × Nat)

def observe (s : Cpu) (i : Instr) : Access :=
  let next := addr s.rip i.len
  let atPC := fun read write => (s.rip, i.len, read, write)
  match i.op with
  | .push .q _ | .call _ => atPC none (some (s.regs.rsp - 8, 8))
  | .pop .q _ | .ret => atPC (some (s.regs.rsp, 8)) none
  | .mov .q _ (.mem ea) | .bin _ .q _ (.mem ea) | .bin .cmp .q (.mem ea) _ =>
    atPC (some (ea.addr s next, 8)) none
  | .mov .q (.mem ea) _ => atPC none (some (ea.addr s next, 8))
  | _ => atPC none none

inductive Fetched (p : Profile) (base continuation : Val) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) (ret : s.rip = continuation) : Fetched p base continuation s [] s
  | next {s t : Cpu} {i : Instr} {events : List Access}
      (running : s.ms = none) (notReturned : s.rip ≠ continuation)
      (load : fetch p base s = some i)
      (tail : Fetched p base continuation (step i s) events t) :
      Fetched p base continuation s (observe s i :: events) t

theorem linkedBytes : (Linked.retirement .linuxX86).bytes = body ∧
    (Linked.retirement .macosX86).bytes = body ∧
    (Linked.retirement .windowsX86).bytes = body := by decide +kernel

end Quic.DropSpaceRecords.X86_64
