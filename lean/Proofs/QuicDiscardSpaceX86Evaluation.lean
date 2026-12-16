import Proofs.QuicDiscardSpaceX86Steps

namespace Quic.DiscardSpace.Machine.X86_64
open Quic.DiscardSpace.Registered Quic.Baseline X86

def listedInstr : Nat → Instr
  | 0 => ⟨.push .q (.reg .rbx), 1⟩
  | 1 => ⟨.push .q (.reg .rbp), 1⟩
  | 2 => ⟨.push .q (.reg .r12), 2⟩
  | 4 => ⟨.push .q (.reg .r13), 2⟩
  | 6 => ⟨.push .q (.reg .r14), 2⟩
  | 8 => ⟨.push .q (.reg .r15), 2⟩
  | 10 => ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩
  | 14 => ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | 17 => ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | 20 => ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
  | 23 => ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
  | 26 => ⟨.lea .q .rdi {base := some .rbp, disp := 8}, 4⟩
  | 30 => ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | 35 => ⟨.call (.rel (-808)), 5⟩
  | 40 => ⟨.mov .q (.reg .r12) (.mem {base := some .rsp, disp := 32}), 5⟩
  | 45 => ⟨.bin .add .q (.reg .r12) (.reg .rbx), 3⟩
  | 48 => ⟨.bin .test .q (.mem {base := some .r12}) (.imm 4), 8⟩
  | 56 => ⟨.jcc .ne 181, 6⟩
  | 62 => ⟨.mov .q (.mem {base := some .r12}) (.imm 4), 8⟩
  | 70 => ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | 73 => ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | 76 => ⟨.call (.rel 1807), 5⟩
  | 81 => ⟨.mov .q (.reg .rdi) (.mem {base := some .r12, disp := 368}), 8⟩
  | 89 => ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩
  | 94 => ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | 99 => ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | 102 => ⟨.call (.rel (-40651)), 5⟩
  | 107 => ⟨.mov .q (.reg .rdi) (.mem {base := some .r12, disp := 392}), 8⟩
  | 115 => ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩
  | 120 => ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | 125 => ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | 128 => ⟨.call (.rel (-40677)), 5⟩
  | 133 => ⟨.mov .q (.mem {base := some .r12, disp := 368}) (.imm 0), 12⟩
  | 145 => ⟨.mov .q (.mem {base := some .r12, disp := 392}) (.imm 0), 12⟩
  | 157 => ⟨.mov .q (.mem {base := some .r12, disp := 376}) (.imm 0), 12⟩
  | 169 => ⟨.mov .q (.mem {base := some .r12, disp := 384}) (.imm 0), 12⟩
  | 181 => ⟨.mov .q (.mem {base := some .r12, disp := 40}) (.imm 0), 9⟩
  | 190 => ⟨.mov .q (.mem {base := some .r12, disp := 48}) (.imm (-1)), 9⟩
  | 199 => ⟨.mov .q (.mem {base := some .r12, disp := 56}) (.imm (-1)), 9⟩
  | 208 => ⟨.mov .q (.mem {base := some .r12, disp := 64}) (.imm (-1)), 9⟩
  | 217 => ⟨.mov .q (.mem {base := some .rbx, disp := 2296}) (.imm 0), 11⟩
  | 228 => ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 231 => ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩
  | 238 => ⟨.call (.rel 4573), 5⟩
  | 243 => ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩
  | 247 => ⟨.pop .q (.reg .r15), 2⟩
  | 249 => ⟨.pop .q (.reg .r14), 2⟩
  | 251 => ⟨.pop .q (.reg .r13), 2⟩
  | 253 => ⟨.pop .q (.reg .r12), 2⟩
  | 255 => ⟨.pop .q (.reg .rbp), 1⟩
  | 256 => ⟨.pop .q (.reg .rbx), 1⟩
  | _ => ⟨.ret, 1⟩

set_option maxRecDepth 240000
set_option maxHeartbeats 4500000 in
theorem decoded {off : Nat} (member : off ∈ x86Sites) :
    decode ((x86Image.drop off).take (width off)) = some (listedInstr off) := by
  have checked : ∀ i ∈ x86Sites, decode ((x86Image.drop i).take (width i)) = some (listedInstr i) :=
    by decide +kernel
  exact checked off member

theorem step_at {s t : Cpu} {base : Address} {es}
    (off : Nat) (site : off ∈ x86Sites)
    (image : readsImage s.mem.read base x86Image) (pc : s.rip = addr base off)
    (live : s.ms = none)
    (tail : Steps base es (step (listedInstr off) s) t) :
    Steps base (observe base off s :: es) s t :=
  .wrapper site pc live (fetchAt base s off _ image site (decoded site)) tail

end Quic.DiscardSpace.Machine.X86_64
