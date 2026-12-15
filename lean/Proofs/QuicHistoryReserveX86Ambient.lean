import Proofs.QuicHeapAllocX86Fetch
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Grants

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

open HeapFree.X86_64 (ambient)

private theorem checkedRip (s : Cpu) (a : Val) : ambient (s.setRipChecked a) = ambient s := by
  unfold Cpu.setRipChecked
  split
  · rfl
  · unfold Cpu.halt;split <;> rfl

open HeapAlloc.Registered (Leases permitted leases_no_code)
open HeapAlloc.X86_64 (HasImage image image_write Steps)

private def SiteFrame (off : Nat) :=
  ∀ {p : HeapAlloc.Registered.Buffers} {s : Cpu} {i : Instr},
    s.rip = HeapAlloc.X86_64.addr p.entry off → s.ms = none →
    HeapAlloc.X86_64.fetch p.entry s = some i → HasImage p.entry s.mem →
    Leases p image.length 8 →
    permitted p image.length 8 (HeapAlloc.X86_64.observe p.entry off s) →
    ambient (step i s) = ambient s ∧ HasImage p.entry (step i s).mem

/-- Check the bytes at the given offset, then reduce both projections of
the decoded instruction. For stores the access scope excludes code bytes. -/
local macro "heap_step " ins:term " writes " out:term : tactic => do
  let finish ← if out.raw.isIdent then `(tactic| exact loaded)
    else `(tactic| exact image_write _ _ _ _ _ loaded (leases_no_code lease scope.2))
  `(tactic| (
  intro p s i pc live fetch loaded lease scope
  rw [HeapAlloc.X86_64.fetchAt _ _ _ $ins loaded pc (by decide) (by rfl)] at fetch
  cases fetch
  constructor
  · simp only [step,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,
      Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,if_true]
    first
    | (rw [checkedRip];try rfl)
    | (split <;> first | rw [checkedRip] | rfl)
    | (simp [ambient,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,Oracle.draw,
        Cpu.writeOperand,Cpu.writeMem,Cpu.setRipChecked,Cpu.halt,Cpu.popValue,
        Flags.add,Flags.sub,Flags.logic,Flags.fromResult]
       repeat' split
       all_goals repeat' first | rfl | apply And.intro)
  · have unchanged : (step $ins s).mem = ($out : Cpu → Mem) s := by
      simp only [step,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,
        Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,if_true]
      simp (config := {decide := true}) [Cpu.setRipChecked,Cpu.halt,Cpu.popValue,Cpu.setRip,Cpu.setReg,
        Cpu.setFlags,Cpu.undefBit,Oracle.draw,Cpu.writeOperand,Cpu.writeMem,Cpu.readOperand,
        Ea.addr,Ea.offset,Scale.toVal,Regs.get,Regs.set,Value.trunc,Value.writeView,Value.zext]
      all_goals
        repeat' split
        all_goals rfl
    rw [unchanged]
    $finish:tactic))

private theorem at0 : SiteFrame 0 := by
  heap_step ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 952 }), 7⟩ writes Cpu.mem

private theorem at7 : SiteFrame 7 := by
  heap_step ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩ writes Cpu.mem

private theorem at10 : SiteFrame 10 := by
  heap_step ⟨.lea .q .rax { base := some .r8, disp := -16 }, 4⟩ writes Cpu.mem

private theorem at14 : SiteFrame 14 := by
  heap_step ⟨.bin .cmp .q (.reg .rsi) (.reg .rax), 3⟩ writes Cpu.mem

private theorem at17 : SiteFrame 17 := by
  heap_step ⟨.jcc .a (195), 6⟩ writes Cpu.mem

private theorem at23 : SiteFrame 23 := by
  heap_step ⟨.bin .add .q (.reg .rsi) (.imm (16)), 4⟩ writes Cpu.mem

private theorem at27 : SiteFrame 27 := by
  heap_step ⟨.mov .d (.reg .rcx) (.imm (6)), 5⟩ writes Cpu.mem

private theorem at32 : SiteFrame 32 := by
  heap_step ⟨.mov .d (.reg .r10) (.imm (64)), 6⟩ writes Cpu.mem

private theorem at38 : SiteFrame 38 := by
  heap_step ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩ writes Cpu.mem

private theorem at41 : SiteFrame 41 := by
  heap_step ⟨.jcc .ae (8), 2⟩ writes Cpu.mem

private theorem at43 : SiteFrame 43 := by
  heap_step ⟨.bin .add .q (.reg .r10) (.reg .r10), 3⟩ writes Cpu.mem

private theorem at46 : SiteFrame 46 := by
  heap_step ⟨.un .inc .q (.reg .rcx), 3⟩ writes Cpu.mem

private theorem at49 : SiteFrame 49 := by
  heap_step ⟨.jmp (.rel (-13)), 2⟩ writes Cpu.mem

private theorem at51 : SiteFrame 51 := by
  heap_step ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩ writes Cpu.mem

private theorem at54 : SiteFrame 54 := by
  heap_step ⟨.mov .q (.reg .r11) (.mem { base := some .rdi, index := some .rcx, scale := .s8, disp := 968 }), 8⟩ writes Cpu.mem

private theorem at62 : SiteFrame 62 := by
  heap_step ⟨.bin .cmp .q (.reg .r11) (.imm (-1)), 4⟩ writes Cpu.mem

private theorem at66 : SiteFrame 66 := by
  heap_step ⟨.jcc .ne (17), 2⟩ writes Cpu.mem

private theorem at68 : SiteFrame 68 := by
  heap_step ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩ writes Cpu.mem

private theorem at71 : SiteFrame 71 := by
  heap_step ⟨.jcc .e (141), 6⟩ writes Cpu.mem

private theorem at77 : SiteFrame 77 := by
  heap_step ⟨.bin .add .q (.reg .r10) (.reg .r10), 3⟩ writes Cpu.mem

private theorem at80 : SiteFrame 80 := by
  heap_step ⟨.un .inc .q (.reg .rcx), 3⟩ writes Cpu.mem

private theorem at83 : SiteFrame 83 := by
  heap_step ⟨.jmp (.rel (-31)), 2⟩ writes Cpu.mem

private theorem at85 : SiteFrame 85 := by
  heap_step ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 944 }), 7⟩ writes Cpu.mem

private theorem at92 : SiteFrame 92 := by
  heap_step ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩ writes Cpu.mem

private theorem at95 : SiteFrame 95 := by
  heap_step ⟨.lea .q .rsi { base := some .r8, index := some .r11 }, 4⟩ writes Cpu.mem

private theorem at99 : SiteFrame 99 := by
  heap_step ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 8 }), 4⟩ writes Cpu.mem

private theorem at103 : SiteFrame 103 := by
  heap_step ⟨.mov .q (.mem { base := some .rdi, index := some .rcx, scale := .s8, disp := 968 }) (.reg .rax), 8⟩ writes
    (fun s : Cpu => s.mem.writeSize .q (s.regs.rdi + s.regs.rcx * 8 + 968) (s.getReg .q .rax))

private theorem at111 : SiteFrame 111 := by
  heap_step ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩ writes Cpu.mem

private theorem at115 : SiteFrame 115 := by
  heap_step ⟨.jcc .e (9), 2⟩ writes Cpu.mem

private theorem at117 : SiteFrame 117 := by
  heap_step ⟨.mov .q (.mem { base := some .r8, index := some .rax, disp := 16 }) (.imm (-1)), 9⟩ writes
    (fun s : Cpu => s.mem.writeSize .q (s.regs.r8 + s.regs.rax + 16) (-1))

private theorem at126 : SiteFrame 126 := by
  heap_step ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩ writes Cpu.mem

private theorem at129 : SiteFrame 129 := by
  heap_step ⟨.jcc .e (51), 2⟩ writes Cpu.mem

private theorem at131 : SiteFrame 131 := by
  heap_step ⟨.un .dec .q (.reg .rcx), 3⟩ writes Cpu.mem

private theorem at134 : SiteFrame 134 := by
  heap_step ⟨.shift .shr .q (.reg .r10) (.imm8 1), 3⟩ writes Cpu.mem

private theorem at137 : SiteFrame 137 := by
  heap_step ⟨.lea .q .rax { base := some .r11, index := some .r10 }, 4⟩ writes Cpu.mem

private theorem at141 : SiteFrame 141 := by
  heap_step ⟨.mov .d (.mem { base := some .r8, index := some .rax }) (.reg .rcx), 4⟩ writes
    (fun s : Cpu => s.mem.writeSize .d (s.regs.r8 + s.regs.rax) (s.getReg .d .rcx))

private theorem at145 : SiteFrame 145 := by
  heap_step ⟨.mov .d (.mem { base := some .r8, index := some .rax, disp := 4 }) (.imm (1)), 9⟩ writes
    (fun s : Cpu => s.mem.writeSize .d (s.regs.r8 + s.regs.rax + 4) (1))

private theorem at154 : SiteFrame 154 := by
  heap_step ⟨.mov .q (.mem { base := some .r8, index := some .rax, disp := 8 }) (.imm (-1)), 9⟩ writes
    (fun s : Cpu => s.mem.writeSize .q (s.regs.r8 + s.regs.rax + 8) (-1))

private theorem at163 : SiteFrame 163 := by
  heap_step ⟨.mov .q (.mem { base := some .r8, index := some .rax, disp := 16 }) (.imm (-1)), 9⟩ writes
    (fun s : Cpu => s.mem.writeSize .q (s.regs.r8 + s.regs.rax + 16) (-1))

private theorem at172 : SiteFrame 172 := by
  heap_step ⟨.mov .q (.mem { base := some .rdi, index := some .rcx, scale := .s8, disp := 968 }) (.reg .rax), 8⟩ writes
    (fun s : Cpu => s.mem.writeSize .q (s.regs.rdi + s.regs.rcx * 8 + 968) (s.getReg .q .rax))

private theorem at180 : SiteFrame 180 := by
  heap_step ⟨.jmp (.rel (-56)), 2⟩ writes Cpu.mem

private theorem at182 : SiteFrame 182 := by
  heap_step ⟨.mov .d (.mem { base := some .rsi }) (.reg .r9), 3⟩ writes
    (fun s : Cpu => s.mem.writeSize .d (s.regs.rsi) (s.getReg .d .r9))

private theorem at185 : SiteFrame 185 := by
  heap_step ⟨.mov .d (.mem { base := some .rsi, disp := 4 }) (.imm (0)), 7⟩ writes
    (fun s : Cpu => s.mem.writeSize .d (s.regs.rsi + 4) (0))

private theorem at192 : SiteFrame 192 := by
  heap_step ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 960 }), 7⟩ writes Cpu.mem

private theorem at199 : SiteFrame 199 := by
  heap_step ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩ writes Cpu.mem

private theorem at202 : SiteFrame 202 := by
  heap_step ⟨.mov .q (.mem { base := some .rdi, disp := 960 }) (.reg .rax), 7⟩ writes
    (fun s : Cpu => s.mem.writeSize .q (s.regs.rdi + 960) (s.getReg .q .rax))

private theorem at209 : SiteFrame 209 := by
  heap_step ⟨.bin .sub .q (.reg .rsi) (.reg .rdi), 3⟩ writes Cpu.mem

private theorem at212 : SiteFrame 212 := by
  heap_step ⟨.bin .add .q (.reg .rsi) (.imm (16)), 4⟩ writes Cpu.mem

private theorem at216 : SiteFrame 216 := by
  heap_step ⟨.jmp (.rel (2)), 2⟩ writes Cpu.mem

private theorem at218 : SiteFrame 218 := by
  heap_step ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩ writes Cpu.mem

private theorem at220 : SiteFrame 220 := by
  heap_step ⟨.mov .q (.mem { base := some .rdx }) (.reg .rsi), 3⟩ writes
    (fun s : Cpu => s.mem.writeSize .q (s.regs.rdx) (s.getReg .q .rsi))

private theorem at223 : SiteFrame 223 := by
  heap_step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ writes Cpu.mem

private theorem at225 : SiteFrame 225 := by
  heap_step ⟨.ret, 1⟩ writes Cpu.mem

private theorem one {p : HeapAlloc.Registered.Buffers} {s : Cpu} {off : Nat} {i : Instr}
    (site : off ∈ HeapAlloc.X86_64.sites) (pc : s.rip = HeapAlloc.X86_64.addr p.entry off)
    (live : s.ms = none) (fetch : HeapAlloc.X86_64.fetch p.entry s = some i)
    (loaded : HasImage p.entry s.mem) (lease : Leases p image.length 8)
    (scope : permitted p image.length 8 (HeapAlloc.X86_64.observe p.entry off s)) :
    ambient (step i s) = ambient s ∧ HasImage p.entry (step i s).mem := by
  simp only [HeapAlloc.X86_64.sites,List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact at0 pc live fetch loaded lease scope
  · exact at7 pc live fetch loaded lease scope
  · exact at10 pc live fetch loaded lease scope
  · exact at14 pc live fetch loaded lease scope
  · exact at17 pc live fetch loaded lease scope
  · exact at23 pc live fetch loaded lease scope
  · exact at27 pc live fetch loaded lease scope
  · exact at32 pc live fetch loaded lease scope
  · exact at38 pc live fetch loaded lease scope
  · exact at41 pc live fetch loaded lease scope
  · exact at43 pc live fetch loaded lease scope
  · exact at46 pc live fetch loaded lease scope
  · exact at49 pc live fetch loaded lease scope
  · exact at51 pc live fetch loaded lease scope
  · exact at54 pc live fetch loaded lease scope
  · exact at62 pc live fetch loaded lease scope
  · exact at66 pc live fetch loaded lease scope
  · exact at68 pc live fetch loaded lease scope
  · exact at71 pc live fetch loaded lease scope
  · exact at77 pc live fetch loaded lease scope
  · exact at80 pc live fetch loaded lease scope
  · exact at83 pc live fetch loaded lease scope
  · exact at85 pc live fetch loaded lease scope
  · exact at92 pc live fetch loaded lease scope
  · exact at95 pc live fetch loaded lease scope
  · exact at99 pc live fetch loaded lease scope
  · exact at103 pc live fetch loaded lease scope
  · exact at111 pc live fetch loaded lease scope
  · exact at115 pc live fetch loaded lease scope
  · exact at117 pc live fetch loaded lease scope
  · exact at126 pc live fetch loaded lease scope
  · exact at129 pc live fetch loaded lease scope
  · exact at131 pc live fetch loaded lease scope
  · exact at134 pc live fetch loaded lease scope
  · exact at137 pc live fetch loaded lease scope
  · exact at141 pc live fetch loaded lease scope
  · exact at145 pc live fetch loaded lease scope
  · exact at154 pc live fetch loaded lease scope
  · exact at163 pc live fetch loaded lease scope
  · exact at172 pc live fetch loaded lease scope
  · exact at180 pc live fetch loaded lease scope
  · exact at182 pc live fetch loaded lease scope
  · exact at185 pc live fetch loaded lease scope
  · exact at192 pc live fetch loaded lease scope
  · exact at199 pc live fetch loaded lease scope
  · exact at202 pc live fetch loaded lease scope
  · exact at209 pc live fetch loaded lease scope
  · exact at212 pc live fetch loaded lease scope
  · exact at216 pc live fetch loaded lease scope
  · exact at218 pc live fetch loaded lease scope
  · exact at220 pc live fetch loaded lease scope
  · exact at223 pc live fetch loaded lease scope
  · exact at225 pc live fetch loaded lease scope

theorem allocAmbient {p : HeapAlloc.Registered.Buffers} {es}
    (run : Steps p.entry es s t) (loaded : HasImage p.entry s.mem)
    (lease : Leases p image.length 8) (scope : ∀ e ∈ es, permitted p image.length 8 e) :
    ambient t = ambient s := by
  induction run with
  | nil => rfl
  | next site pc live fetch _ ih =>
    have h := one site pc live fetch loaded lease (scope _ List.mem_cons_self)
    exact (ih h.2 (fun _ he => scope _ (List.mem_cons_of_mem _ he))).trans h.1


end Quic.HistoryReserve.X86_64
