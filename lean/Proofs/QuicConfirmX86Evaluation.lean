import Proofs.QuicConfirmX86Steps

namespace Quic.Confirm.Machine.X86_64
open Quic.Confirm.Registered Quic.Baseline X86

def listedInstr : Nat → Instr
  | 0 => ⟨.push .q (.reg .rbx), 1⟩
  | 1 => ⟨.push .q (.reg .rbp), 1⟩
  | 2 => ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩
  | 6 => ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩
  | 9 => ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | 12 => ⟨.bin .add .q (.reg .rbx) (.reg .rbp), 3⟩
  | 15 => ⟨.bin .or .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 5⟩
  | 20 => ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 23 => ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
  | 27 => ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 1), 9⟩
  | 36 => ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | 39 => ⟨.call (.rel (-316)), 5⟩
  | 44 => ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx, disp := 2032}), 7⟩
  | 51 => ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩
  | 56 => ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | 61 => ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
  | 64 => ⟨.call (.rel (-40885)), 5⟩
  | 69 => ⟨.mov .q (.mem {base := some .rbx, disp := 2032}) (.imm 0), 11⟩
  | 80 => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 82 => ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩
  | 86 => ⟨.pop .q (.reg .rbp), 1⟩
  | 87 => ⟨.pop .q (.reg .rbx), 1⟩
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

end Quic.Confirm.Machine.X86_64
