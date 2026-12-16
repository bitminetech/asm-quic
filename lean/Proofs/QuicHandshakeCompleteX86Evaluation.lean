import Proofs.QuicHandshakeCompleteX86Steps

namespace Quic.HandshakeComplete.Machine.X86_64
open Quic.HandshakeComplete.Registered Quic.Baseline X86

def listedInstr : Nat → Instr
  | 0 => ⟨.push .q (.reg .rbx), 1⟩
  | 1 => ⟨.push .q (.reg .rbp), 1⟩
  | 2 => ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | 6 => ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | 9 => ⟨.bin .add .q (.reg .rbx) (.reg .rdi), 3⟩
  | 12 => ⟨.mov .q (.reg .rbp) (.mem {base := some .rbx, disp := 2032}), 7⟩
  | 19 => ⟨.bin .add .q (.reg .rbp) (.reg .rdi), 3⟩
  | 22 => ⟨.mov .q (.mem {base := some .rbp}) (.imm 9), 8⟩
  | 30 => ⟨.bin .or .q (.mem {base := some .rbx, disp := 72}) (.imm 18), 5⟩
  | 35 => ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.imm 2), 8⟩
  | 43 => ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
  | 48 => ⟨.jcc .e 29, 2⟩
  | 50 => ⟨.bin .or .q (.mem {base := some .rbx, disp := 72}) (.imm 72), 5⟩
  | 55 => ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 58 => ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
  | 62 => ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 1), 9⟩
  | 71 => ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | 74 => ⟨.call (.rel 2801), 5⟩
  | 79 => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 81 => ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
  | 85 => ⟨.pop .q (.reg .rbp), 1⟩
  | 86 => ⟨.pop .q (.reg .rbx), 1⟩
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

end Quic.HandshakeComplete.Machine.X86_64
