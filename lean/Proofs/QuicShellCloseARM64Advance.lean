import Proofs.QuicShellCloseARM64Store

namespace Quic.ShellClose.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false

theorem advance_linux {l : Load .linuxArm} (e : Loaded .linux l p s)
    (h : Active .linux p s k i (n+1) u) (bound : n < 4)
    (start : u.pc = plus p.entry 60) :
    ∃ t, Segment (engine .linux p) p.ret u
      [cpu .linuxArm p i 60 4 .none,cpu .linuxArm p i 64 4 .none,cpu .linuxArm p i 68 4 .none] t ∧
      LoopState .linux p s k (i+1) n t ∧ t.mem = u.mem := by
  have broad := h.broad
  let t1 := op9100a2b5 u
  have pc0 : u.pc = plus p.entry 60 := start
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 40 false) = ⟨plus p.entry 60,4,Operand.data .linuxArm p i .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opd1000694 t1
  have pc1 : t1.pc = plus p.entry 64 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .SUB (.gpr 20) (.gpr 20) 1 false) = ⟨plus p.entry 64,4,Operand.data .linuxArm p i .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opb5ffff54 t2
  have pc2 : t2.pc = plus p.entry 68 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.cbz .W64 true (.gpr 20) (-24)) = ⟨plus p.entry 68,4,Operand.data .linuxArm p i .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have left : reg t2 20 = BitVec.ofNat 64 n := by
    change reg u 20-1 = _
    rw [h.left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases vals with rfl|rfl|rfl|rfl <;> rfl
  have test : (reg t2 20 == 0#64) = decide (n = 0) := by
    rw [left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases vals with rfl|rfl|rfl|rfl <;> rfl
  have branch : opb5ffff54 t2 = {t2 with pc := dest .linux p n} := by
    unfold opb5ffff54
    rw [test]
    by_cases zero : n = 0 <;>
      simp [zero,dest,afterLoop,pc2,plus,BitVec.add_assoc]
  refine ⟨t3,?_,?_⟩
  rotate_left
  · unfold t3
    rw [branch]
    refine ⟨⟨⟨h.frame,h.broad,h.stored,h.live,h.sp,
      h.x18,h.vec,h.tp⟩,rfl,h.ctx,?_,left⟩,rfl⟩
    change reg u 21+40 = p.slot (i+1)
    rw [h.cursor];exact slotNext _ _
  refine congrStep (bodyStep (t := u) e broad ⟨15,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 40 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op9100a2b5_eq _ u]
  refine congrStep (bodyStep (t := t1) e broad ⟨16,by decide⟩
    (.addSubImm .W64 .SUB (.gpr 20) (.gpr 20) 1 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
  rw [opd1000694_eq _ t1]
  refine congrStep (bodyStep (t := t2) e broad ⟨17,by decide⟩
    (.cbz .W64 true (.gpr 20) (-24)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
  rw [opb5ffff54_eq _ t2]
  exact .nil _

theorem advance_macos {l : Load .macosArm} (e : Loaded .macos l p s)
    (h : Active .macos p s k i (n+1) u) (bound : n < 4)
    (start : u.pc = plus p.entry 56) :
    ∃ t, Segment (engine .macos p) p.ret u
      [cpu .macosArm p i 56 4 .none,cpu .macosArm p i 60 4 .none,cpu .macosArm p i 64 4 .none] t ∧
      LoopState .macos p s k (i+1) n t ∧ t.mem = u.mem := by
  have broad := h.broad
  let t1 := op9100a2b5 u
  have pc0 : u.pc = plus p.entry 56 := start
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 40 false) = ⟨plus p.entry 56,4,Operand.data .macosArm p i .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opd1000694 t1
  have pc1 : t1.pc = plus p.entry 60 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .SUB (.gpr 20) (.gpr 20) 1 false) = ⟨plus p.entry 60,4,Operand.data .macosArm p i .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opb5ffff74 t2
  have pc2 : t2.pc = plus p.entry 64 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.cbz .W64 true (.gpr 20) (-20)) = ⟨plus p.entry 64,4,Operand.data .macosArm p i .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have left : reg t2 20 = BitVec.ofNat 64 n := by
    change reg u 20-1 = _
    rw [h.left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases vals with rfl|rfl|rfl|rfl <;> rfl
  have test : (reg t2 20 == 0#64) = decide (n = 0) := by
    rw [left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases vals with rfl|rfl|rfl|rfl <;> rfl
  have branch : opb5ffff74 t2 = {t2 with pc := dest .macos p n} := by
    unfold opb5ffff74
    rw [test]
    by_cases zero : n = 0 <;>
      simp [zero,dest,afterLoop,pc2,plus,BitVec.add_assoc]
  refine ⟨t3,?_,?_⟩
  rotate_left
  · unfold t3
    rw [branch]
    refine ⟨⟨⟨h.frame,h.broad,h.stored,h.live,h.sp,
      h.x18,h.vec,h.tp⟩,rfl,h.ctx,?_,left⟩,rfl⟩
    change reg u 21+40 = p.slot (i+1)
    rw [h.cursor];exact slotNext _ _
  refine congrStep (bodyStep (t := u) e broad ⟨14,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 40 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op9100a2b5_eq _ u]
  refine congrStep (bodyStep (t := t1) e broad ⟨15,by decide⟩
    (.addSubImm .W64 .SUB (.gpr 20) (.gpr 20) 1 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
  rw [opd1000694_eq _ t1]
  refine congrStep (bodyStep (t := t2) e broad ⟨16,by decide⟩
    (.cbz .W64 true (.gpr 20) (-20)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
  rw [opb5ffff74_eq _ t2]
  exact .nil _

theorem advance_windows {l : Load .windowsArm} (e : Loaded .windows l p s)
    (h : Active .windows p s k i (n+1) u) (bound : n < 4)
    (start : u.pc = plus p.entry 64) :
    ∃ t, Segment (engine .windows p) p.ret u
      [cpu .windowsArm p i 64 4 .none,cpu .windowsArm p i 68 4 .none,cpu .windowsArm p i 72 4 .none] t ∧
      LoopState .windows p s k (i+1) n t ∧ t.mem = u.mem := by
  have broad := h.broad
  let t1 := op9100a2b5 u
  have pc0 : u.pc = plus p.entry 64 := start
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 40 false) = ⟨plus p.entry 64,4,Operand.data .windowsArm p i .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opd1000694 t1
  have pc1 : t1.pc = plus p.entry 68 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .SUB (.gpr 20) (.gpr 20) 1 false) = ⟨plus p.entry 68,4,Operand.data .windowsArm p i .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opb5ffff34 t2
  have pc2 : t2.pc = plus p.entry 72 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.cbz .W64 true (.gpr 20) (-28)) = ⟨plus p.entry 72,4,Operand.data .windowsArm p i .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have left : reg t2 20 = BitVec.ofNat 64 n := by
    change reg u 20-1 = _
    rw [h.left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases vals with rfl|rfl|rfl|rfl <;> rfl
  have test : (reg t2 20 == 0#64) = decide (n = 0) := by
    rw [left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases vals with rfl|rfl|rfl|rfl <;> rfl
  have branch : opb5ffff34 t2 = {t2 with pc := dest .windows p n} := by
    unfold opb5ffff34
    rw [test]
    by_cases zero : n = 0 <;>
      simp [zero,dest,afterLoop,pc2,plus,BitVec.add_assoc]
  refine ⟨t3,?_,?_⟩
  rotate_left
  · unfold t3
    rw [branch]
    refine ⟨⟨⟨h.frame,h.broad,h.stored,h.live,h.sp,
      h.x18,h.vec,h.tp⟩,rfl,h.ctx,?_,left⟩,rfl⟩
    change reg u 21+40 = p.slot (i+1)
    rw [h.cursor];exact slotNext _ _
  refine congrStep (bodyStep (t := u) e broad ⟨16,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 40 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op9100a2b5_eq _ u]
  refine congrStep (bodyStep (t := t1) e broad ⟨17,by decide⟩
    (.addSubImm .W64 .SUB (.gpr 20) (.gpr 20) 1 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
  rw [opd1000694_eq _ t1]
  refine congrStep (bodyStep (t := t2) e broad ⟨18,by decide⟩
    (.cbz .W64 true (.gpr 20) (-28)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
  rw [opb5ffff34_eq _ t2]
  exact .nil _


end Quic.ShellClose.ARM64
