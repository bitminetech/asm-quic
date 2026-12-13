import Models.QuicDerIntGetX86_64
import Expected.QuicDerSigGetLinked

namespace Quic.DerSigGet.X86_64

open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address)

def instructions : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩,
   ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 8}) (.imm 8), 5⟩,
   ⟨.jcc .b 171, 6⟩,
   ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 16}) (.imm 64), 5⟩,
   ⟨.jcc .b 160, 6⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdi), 5⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdx), 5⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rcx), 5⟩,
   ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩,
   ⟨.bin .cmp .q (.reg .r8) (.imm 8), 4⟩,
   ⟨.jcc .b 139, 6⟩,
   ⟨.bin .cmp .q (.reg .r8) (.imm 72), 4⟩,
   ⟨.jcc .a 129, 6⟩,
   ⟨.bin .cmp .b (.mem {base := some .rdi}) (.imm 48), 3⟩,
   ⟨.jcc .ne 124, 2⟩,
   ⟨.movx .zero .d .b .rax (.mem {base := some .rdi, disp := 1}), 4⟩,
   ⟨.lea .q .r9 {base := some .r8, disp := -2}, 4⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩,
   ⟨.jcc .ne 111, 2⟩,
   ⟨.mov .q (.mem {base := some .rsp}) (.reg .r8), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 2), 9⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 8), 9⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 32), 9⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩,
   ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩,
   ⟨.call (.rel (-350)), 5⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .e 57, 2⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩,
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 40}), 5⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩,
   ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩,
   ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 56}), 5⟩,
   ⟨.bin .add .q (.reg .rcx) (.imm 32), 4⟩,
   ⟨.call (.rel (-392)), 5⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩,
   ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp}), 4⟩,
   ⟨.jcc .ne 14, 2⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.jmp (.rel 9), 2⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.jmp (.rel 12), 2⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩,
   ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩,
   ⟨.ret, 1⟩]

def table : List (Nat × Instr) := offsetsX86_64.zip instructions

def fetchWrapper (base : Address) (s : Cpu) : Option Instr := do
  let (offset, inst) ← table.find? fun r => r.1 = (s.rip - base).toNat
  let bytes := (List.range inst.len).map fun i => UInt8.ofBitVec (s.mem.read (address s.rip i))
  if bytes = (imageX86_64.drop offset).take inst.len then some inst else none

def fetch (wrapper integer : Address) (s : Cpu) : Option Instr :=
  (fetchWrapper wrapper s).orElse fun _ => Quic.DerIntGet.X86_64.fetch integer s

def observe (inst : Instr) (s : Cpu) : Access :=
  let next := address s.rip inst.len
  match inst.op with
  | .bin .cmp .q (.reg _) (.mem ea) =>
      ⟨s.rip, some (ea.addr s next, 8), none⟩
  | .call _ => ⟨s.rip, none, some (s.regs.rsp - 8, 8)⟩
  | _ => Quic.DerIntGet.X86_64.observe inst s

inductive Executes (wrapper integer : Address) : List Access → Cpu → Cpu → Prop where
  | stop (s : Cpu) : Executes wrapper integer [] s s
  | next {es : List Access} {s t : Cpu} {inst : Instr}
      (live : s.ms = none) (loaded : fetch wrapper integer s = some inst)
      (tail : Executes wrapper integer es (step inst s) t) :
      Executes wrapper integer (observe inst s :: es) s t

def HasImage (base : Address) (m : Mem) : Prop :=
  ∀ i, i < imageX86_64.length → m.read (address base i) = imageX86_64[i]!.toBitVec

end Quic.DerSigGet.X86_64
