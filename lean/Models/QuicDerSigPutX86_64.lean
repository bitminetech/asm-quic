import Models.QuicDerIntPutX86_64
import Expected.QuicDerSigPutLinked

namespace Quic.DerSigPut.X86_64

open X86
open Quic.Baseline (Address Region)
open Quic.DerIntPut (Access address region slice)
open Quic.Put24.Contract (Load Profile)

def instructions : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩,
   ⟨.bin .add .q (.reg .rsi) (.imm 2), 4⟩,
   ⟨.lea .q .rdx {base := some .rsp, disp := 24}, 5⟩,
   ⟨.call (.rel (-128)), 5⟩,
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.imm 32), 4⟩,
   ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩,
   ⟨.lea .q .rsi {base := some .rsi, index := some .rax, disp := 2}, 5⟩,
   ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩,
   ⟨.call (.rel (-161)), 5⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩,
   ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩,
   ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩,
   ⟨.mov .b (.mem {base := some .rsi}) (.imm 0x30), 3⟩,
   ⟨.mov .b (.mem {base := some .rsi, disp := 1}) (.reg .rax), 3⟩,
   ⟨.bin .add .q (.reg .rax) (.imm 2), 4⟩,
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩,
   ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩,
   ⟨.ret, 1⟩]

def table : List (Nat × Instr) := offsetsX86_64.zip instructions

def fetchWrapper (base : Address) (s : Cpu) : Option Instr := do
  let (offset, inst) ← table.find? fun r => r.1 = (s.rip - base).toNat
  let bytes := (List.range inst.len).map fun i => UInt8.ofBitVec (s.mem.read (address s.rip i))
  if bytes = (imageX86_64.drop offset).take inst.len then some inst else none

def fetch (wrapper integer : Address) (s : Cpu) : Option Instr :=
  (fetchWrapper wrapper s).orElse fun _ => Quic.DerIntPut.X86_64.fetch integer s

def observe (inst : Instr) (s : Cpu) : Access :=
  let next := address s.rip inst.len
  match inst.op with
  | .mov .q (.reg _) (.mem ea) | .bin .add .q (.reg _) (.mem ea) =>
      ⟨s.rip, some (ea.addr s next, 8), none⟩
  | .call _ => ⟨s.rip, none, some (s.regs.rsp - 8, 8)⟩
  | _ => Quic.DerIntPut.X86_64.observe inst s

inductive Executes (wrapper integer : Address) : List Access → Cpu → Cpu → Prop where
  | stop (s : Cpu) : Executes wrapper integer [] s s
  | next {es : List Access} {s t : Cpu} {inst : Instr}
      (live : s.ms = none) (loaded : fetch wrapper integer s = some inst)
      (tail : Executes wrapper integer es (step inst s) t) :
      Executes wrapper integer (observe inst s :: es) s t

def HasImage (base : Address) (m : Mem) : Prop :=
  ∀ i, i < imageX86_64.length → m.read (address base i) = imageX86_64[i]!.toBitVec

end Quic.DerSigPut.X86_64
