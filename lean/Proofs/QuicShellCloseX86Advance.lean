import Proofs.QuicShellCloseX86Store

namespace Quic.ShellClose.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false

theorem advance_linux {l : Load .linuxX86} (e : Loaded .linux l p s)
    (h : Active .linux p s k i (n+1) u) (bound : n < 4)
    (start : u.rip = plus p.entry 42) :
    ∃ t, Segment (engine .linux p) p.ret u
      [cpu .linuxX86 p i 42 4 .none,cpu .linuxX86 p i 46 2 .none,cpu .linuxX86 p i 48 2 .none] t ∧
      LoopState .linux p s k (i+1) n t ∧ t.mem = u.mem := by
  have broad := h.broad
  let t1 := op4883c328 u
  have pc0 : u.rip = plus p.entry 42 := start
  have ev0 : observe u ⟨.bin .add .q (.reg .rbx) (.imm 40), 4⟩ = ⟨plus p.entry 42,4,Operand.data .linuxX86 p i .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opffcd t1
  have pc1 : t1.rip = plus p.entry 46 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.un .dec .d (.reg .rbp), 2⟩ = ⟨plus p.entry 46,2,Operand.data .linuxX86 p i .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op75ea t2
  have pc2 : t2.rip = plus p.entry 48 := by
    change t1.rip+2 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.jcc .ne (-22), 2⟩ = ⟨plus p.entry 48,2,Operand.data .linuxX86 p i .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have left : t2.regs.rbp = BitVec.ofNat 64 n := by
    change Value.trunc .d (Value.trunc .d u.regs.rbp-1) = _
    rw [h.left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases vals with rfl|rfl|rfl|rfl <;> rfl
  have test : (Cc.ne.eval t2.flags) = decide (n ≠ 0) := by
    change Cc.ne.eval (Flags.dec .d (Value.trunc .d u.regs.rbp) t1.flags) = _
    rw [h.left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases vals with rfl|rfl|rfl|rfl <;> rfl
  have codeOK : canonical (plus p.entry 28) = true := by
    apply e.canonicalCode
    have hit := offset_in e.geometry.code
      (inside_offset e.geometry.code (d := 28) (w := 1) (by change _ ≤ (image .linuxX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  unfold plus at codeOK
  have taken : t2.rip+2+(-22) = plus p.entry 28 := by
    rw [pc2];unfold plus;bv_omega
  have branch : op75ea t2 = {t2 with rip := dest .linux p n} := by
    unfold op75ea
    rw [test,taken]
    by_cases zero : n = 0 <;>
      simp [zero,dest,afterLoop,Cpu.setRipChecked,Cpu.setRip,codeOK,pc2,plus,BitVec.add_assoc]
  refine ⟨t3,?_,?_⟩
  rotate_left
  · unfold t3
    rw [branch]
    refine ⟨⟨⟨h.frame,h.broad,h.stored,h.live,h.sp,
      h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,?_,left⟩,rfl⟩
    change u.regs.rbx+40 = p.slot (i+1)
    rw [h.cursor];exact slotNext _ _
  refine congrStep (bodyStep (t := u) e broad 42 4 (by decide) (by decide) (by decide)
    ⟨.bin .add .q (.reg .rbx) (.imm 40), 4⟩ (by rfl) pc0 h.live ?_) ev0
  rw [op4883c328_eq u h.live]
  refine congrStep (bodyStep (t := t1) e broad 46 2 (by decide) (by decide) (by decide)
    ⟨.un .dec .d (.reg .rbp), 2⟩ (by rfl) pc1 h.live ?_) ev1
  rw [opffcd_eq t1 h.live]
  refine congrStep (bodyStep (t := t2) e broad 48 2 (by decide) (by decide) (by decide)
    ⟨.jcc .ne (-22), 2⟩ (by rfl) pc2 h.live ?_) ev2
  rw [op75ea_eq t2 h.live]
  exact .nil _

theorem advance_macos {l : Load .macosX86} (e : Loaded .macos l p s)
    (h : Active .macos p s k i (n+1) u) (bound : n < 4)
    (start : u.rip = plus p.entry 39) :
    ∃ t, Segment (engine .macos p) p.ret u
      [cpu .macosX86 p i 39 4 .none,cpu .macosX86 p i 43 2 .none,cpu .macosX86 p i 45 2 .none] t ∧
      LoopState .macos p s k (i+1) n t ∧ t.mem = u.mem := by
  have broad := h.broad
  let t1 := op4883c328 u
  have pc0 : u.rip = plus p.entry 39 := start
  have ev0 : observe u ⟨.bin .add .q (.reg .rbx) (.imm 40), 4⟩ = ⟨plus p.entry 39,4,Operand.data .macosX86 p i .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opffcd t1
  have pc1 : t1.rip = plus p.entry 43 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.un .dec .d (.reg .rbp), 2⟩ = ⟨plus p.entry 43,2,Operand.data .macosX86 p i .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op75ed t2
  have pc2 : t2.rip = plus p.entry 45 := by
    change t1.rip+2 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.jcc .ne (-19), 2⟩ = ⟨plus p.entry 45,2,Operand.data .macosX86 p i .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have left : t2.regs.rbp = BitVec.ofNat 64 n := by
    change Value.trunc .d (Value.trunc .d u.regs.rbp-1) = _
    rw [h.left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases vals with rfl|rfl|rfl|rfl <;> rfl
  have test : (Cc.ne.eval t2.flags) = decide (n ≠ 0) := by
    change Cc.ne.eval (Flags.dec .d (Value.trunc .d u.regs.rbp) t1.flags) = _
    rw [h.left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases vals with rfl|rfl|rfl|rfl <;> rfl
  have codeOK : canonical (plus p.entry 28) = true := by
    apply e.canonicalCode
    have hit := offset_in e.geometry.code
      (inside_offset e.geometry.code (d := 28) (w := 1) (by change _ ≤ (image .macosX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  unfold plus at codeOK
  have taken : t2.rip+2+(-19) = plus p.entry 28 := by
    rw [pc2];unfold plus;bv_omega
  have branch : op75ed t2 = {t2 with rip := dest .macos p n} := by
    unfold op75ed
    rw [test,taken]
    by_cases zero : n = 0 <;>
      simp [zero,dest,afterLoop,Cpu.setRipChecked,Cpu.setRip,codeOK,pc2,plus,BitVec.add_assoc]
  refine ⟨t3,?_,?_⟩
  rotate_left
  · unfold t3
    rw [branch]
    refine ⟨⟨⟨h.frame,h.broad,h.stored,h.live,h.sp,
      h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,?_,left⟩,rfl⟩
    change u.regs.rbx+40 = p.slot (i+1)
    rw [h.cursor];exact slotNext _ _
  refine congrStep (bodyStep (t := u) e broad 39 4 (by decide) (by decide) (by decide)
    ⟨.bin .add .q (.reg .rbx) (.imm 40), 4⟩ (by rfl) pc0 h.live ?_) ev0
  rw [op4883c328_eq u h.live]
  refine congrStep (bodyStep (t := t1) e broad 43 2 (by decide) (by decide) (by decide)
    ⟨.un .dec .d (.reg .rbp), 2⟩ (by rfl) pc1 h.live ?_) ev1
  rw [opffcd_eq t1 h.live]
  refine congrStep (bodyStep (t := t2) e broad 45 2 (by decide) (by decide) (by decide)
    ⟨.jcc .ne (-19), 2⟩ (by rfl) pc2 h.live ?_) ev2
  rw [op75ed_eq t2 h.live]
  exact .nil _

theorem advance_windows {l : Load .windowsX86} (e : Loaded .windows l p s)
    (h : Active .windows p s k i (n+1) u) (bound : n < 4)
    (start : u.rip = plus p.entry 47) :
    ∃ t, Segment (engine .windows p) p.ret u
      [cpu .windowsX86 p i 47 4 .none,cpu .windowsX86 p i 51 2 .none,cpu .windowsX86 p i 53 2 .none] t ∧
      LoopState .windows p s k (i+1) n t ∧ t.mem = u.mem := by
  have broad := h.broad
  let t1 := op4883c328 u
  have pc0 : u.rip = plus p.entry 47 := start
  have ev0 : observe u ⟨.bin .add .q (.reg .rbx) (.imm 40), 4⟩ = ⟨plus p.entry 47,4,Operand.data .windowsX86 p i .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opffcd t1
  have pc1 : t1.rip = plus p.entry 51 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.un .dec .d (.reg .rbp), 2⟩ = ⟨plus p.entry 51,2,Operand.data .windowsX86 p i .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op75e5 t2
  have pc2 : t2.rip = plus p.entry 53 := by
    change t1.rip+2 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.jcc .ne (-27), 2⟩ = ⟨plus p.entry 53,2,Operand.data .windowsX86 p i .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have left : t2.regs.rbp = BitVec.ofNat 64 n := by
    change Value.trunc .d (Value.trunc .d u.regs.rbp-1) = _
    rw [h.left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases vals with rfl|rfl|rfl|rfl <;> rfl
  have test : (Cc.ne.eval t2.flags) = decide (n ≠ 0) := by
    change Cc.ne.eval (Flags.dec .d (Value.trunc .d u.regs.rbp) t1.flags) = _
    rw [h.left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases vals with rfl|rfl|rfl|rfl <;> rfl
  have codeOK : canonical (plus p.entry 28) = true := by
    apply e.canonicalCode
    have hit := offset_in e.geometry.code
      (inside_offset e.geometry.code (d := 28) (w := 1) (by change _ ≤ (image .windowsX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  unfold plus at codeOK
  have taken : t2.rip+2+(-27) = plus p.entry 28 := by
    rw [pc2];unfold plus;bv_omega
  have branch : op75e5 t2 = {t2 with rip := dest .windows p n} := by
    unfold op75e5
    rw [test,taken]
    by_cases zero : n = 0 <;>
      simp [zero,dest,afterLoop,Cpu.setRipChecked,Cpu.setRip,codeOK,pc2,plus,BitVec.add_assoc]
  refine ⟨t3,?_,?_⟩
  rotate_left
  · unfold t3
    rw [branch]
    refine ⟨⟨⟨h.frame,h.broad,h.stored,h.live,h.sp,
      h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,?_,left⟩,rfl⟩
    change u.regs.rbx+40 = p.slot (i+1)
    rw [h.cursor];exact slotNext _ _
  refine congrStep (bodyStep (t := u) e broad 47 4 (by decide) (by decide) (by decide)
    ⟨.bin .add .q (.reg .rbx) (.imm 40), 4⟩ (by rfl) pc0 h.live ?_) ev0
  rw [op4883c328_eq u h.live]
  refine congrStep (bodyStep (t := t1) e broad 51 2 (by decide) (by decide) (by decide)
    ⟨.un .dec .d (.reg .rbp), 2⟩ (by rfl) pc1 h.live ?_) ev1
  rw [opffcd_eq t1 h.live]
  refine congrStep (bodyStep (t := t2) e broad 53 2 (by decide) (by decide) (by decide)
    ⟨.jcc .ne (-27), 2⟩ (by rfl) pc2 h.live ?_) ev2
  rw [op75e5_eq t2 h.live]
  exact .nil _


end Quic.ShellClose.X86_64
