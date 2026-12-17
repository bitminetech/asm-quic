import Proofs.QuicShellWaitX86Row



namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem address_linux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) {us i : Nat}
    (h : Loop .linux p s w us i 145 u) (lt : i < w.sockets.length)
    (data : u.regs.rax = w.sockets[i]) :
    ∃ t, Segment (engine .linux p) p.ret u [] t ∧
      Loop .linux p s w us i 145 t ∧ t.regs.rax = w.sockets[i] ∧ t.regs.rsp+t.regs.r13*8 = row .linux p i := by
  have bound : i < 4 := Nat.lt_of_lt_of_le lt input.permitted.1
  refine ⟨u,.nil _,h,data,?_⟩
  rw [h.sp,h.idx]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp [row,Wait.arrayBase,Wait.arrayOffset,Wait.stride,profile,plus,BitVec.add_assoc]

theorem address_macos {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) {us i : Nat}
    (h : Loop .macos p s w us i 110 u) (lt : i < w.sockets.length)
    (data : u.regs.rax = w.sockets[i]) :
    ∃ t, Segment (engine .macos p) p.ret u [] t ∧
      Loop .macos p s w us i 110 t ∧ t.regs.rax = w.sockets[i] ∧ t.regs.rsp+t.regs.r13*8 = row .macos p i := by
  have bound : i < 4 := Nat.lt_of_lt_of_le lt input.permitted.1
  refine ⟨u,.nil _,h,data,?_⟩
  rw [h.sp,h.idx]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp [row,Wait.arrayBase,Wait.arrayOffset,Wait.stride,profile,plus,BitVec.add_assoc]

theorem address_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) {us i : Nat}
    (h : Loop .windows p s w us i 97 u) (lt : i < w.sockets.length)
    (data : u.regs.rax = w.sockets[i]) :
    ∃ t, Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 97 3 .none,cpu .wait .windowsX86 p 100 4 .none] t ∧
      Loop .windows p s w us i 104 t ∧ t.regs.rax = w.sockets[i] ∧ t.regs.rsp+t.regs.rcx+48 = row .windows p i := by
  have bound : i < 4 := Nat.lt_of_lt_of_le lt input.permitted.1
  let t1 := op4c89e9 u
  have pc0 : u.rip = plus p.entry 97 := h.loc
  have ev0 : observe u ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ = ⟨plus p.entry 97,3,Operand.data .wait .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op48c1e104 t1
  have pc1 : t1.rip = plus p.entry 100 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.shift .shl .q (.reg .rcx) (.imm8 4), 4⟩ = ⟨plus p.entry 100,4,Operand.data .wait .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.rip = plus p.entry 104 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 97 3 .none,cpu .wait .windowsX86 p 100 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 97 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c89e9_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 100 4 (by decide) (by decide) (by decide)
      ⟨.shift .shl .q (.reg .rcx) (.imm8 4), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op48c1e104_eq t1 h.live]
    exact .nil _
  refine ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,loc,h.timed,h.count,h.idx,h.rows⟩,data,?_⟩
  change u.regs.rsp+(u.regs.r13 <<< (4 : Nat))+48 = _
  rw [h.sp,h.idx]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp [row,Wait.arrayBase,Wait.arrayOffset,Wait.stride,profile,plus,BitVec.add_assoc]

end Quic.ShellTime.X86_64.WaitProof
