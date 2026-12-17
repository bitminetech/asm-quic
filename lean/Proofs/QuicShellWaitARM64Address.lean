import Proofs.QuicShellWaitARM64Row



namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem address_linux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) {us i : Nat}
    (h : Loop .linux p s w us i 152 u) (lt : i < w.sockets.length)
    (data : reg u 9 = w.sockets[i]) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 152 4 .none,cpu .wait .linuxArm p 156 4 .none] t ∧
      Loop .linux p s w us i 160 t ∧ reg t 9 = w.sockets[i] ∧ reg t 10 = row .linux p i := by
  have bound : i < 4 := Nat.lt_of_lt_of_le lt input.permitted.1
  let t1 := op910183ea u
  have pc0 : u.pc = plus p.entry 152 := h.loc
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 10) .sp 96 false) = ⟨plus p.entry 152,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op8b160d4a t1
  have pc1 : t1.pc = plus p.entry 156 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 22) .LSL 3) = ⟨plus p.entry 156,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 160 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 152 4 .none,cpu .wait .linuxArm p 156 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨38,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 10) .sp 96 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910183ea_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨39,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 22) .LSL 3) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op8b160d4a_eq _ t1]
    exact .nil _
  refine ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,h.timed,h.count,h.idx,h.rows⟩,data,?_⟩
  change u.sp+96+(reg u 22 <<< (3 : Nat)) = _
  rw [h.sp,h.idx]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp [row,Wait.arrayBase,Wait.arrayOffset,Wait.stride,profile,plus,BitVec.add_assoc]

theorem address_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) {us i : Nat}
    (h : Loop .macos p s w us i 116 u) (lt : i < w.sockets.length)
    (data : reg u 9 = w.sockets[i]) :
    ∃ t, Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 116 4 .none,cpu .wait .macosArm p 120 4 .none] t ∧
      Loop .macos p s w us i 124 t ∧ reg t 9 = w.sockets[i] ∧ reg t 10 = row .macos p i := by
  have bound : i < 4 := Nat.lt_of_lt_of_le lt input.permitted.1
  let t1 := op910183ea u
  have pc0 : u.pc = plus p.entry 116 := h.loc
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 10) .sp 96 false) = ⟨plus p.entry 116,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op8b160d4a t1
  have pc1 : t1.pc = plus p.entry 120 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 22) .LSL 3) = ⟨plus p.entry 120,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 124 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 116 4 .none,cpu .wait .macosArm p 120 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨29,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 10) .sp 96 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910183ea_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨30,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 22) .LSL 3) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op8b160d4a_eq _ t1]
    exact .nil _
  refine ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,h.timed,h.count,h.idx,h.rows⟩,data,?_⟩
  change u.sp+96+(reg u 22 <<< (3 : Nat)) = _
  rw [h.sp,h.idx]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp [row,Wait.arrayBase,Wait.arrayOffset,Wait.stride,profile,plus,BitVec.add_assoc]

theorem address_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) {us i : Nat}
    (h : Loop .windows p s w us i 112 u) (lt : i < w.sockets.length)
    (data : reg u 9 = w.sockets[i]) :
    ∃ t, Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 112 4 .none,cpu .wait .windowsArm p 116 4 .none] t ∧
      Loop .windows p s w us i 120 t ∧ reg t 9 = w.sockets[i] ∧ reg t 10 = row .windows p i := by
  have bound : i < 4 := Nat.lt_of_lt_of_le lt input.permitted.1
  let t1 := op910183ea u
  have pc0 : u.pc = plus p.entry 112 := h.loc
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 10) .sp 96 false) = ⟨plus p.entry 112,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op8b16114a t1
  have pc1 : t1.pc = plus p.entry 116 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 22) .LSL 4) = ⟨plus p.entry 116,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 120 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 112 4 .none,cpu .wait .windowsArm p 116 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨28,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 10) .sp 96 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910183ea_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨29,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 22) .LSL 4) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op8b16114a_eq _ t1]
    exact .nil _
  refine ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,h.timed,h.count,h.idx,h.rows⟩,data,?_⟩
  change u.sp+96+(reg u 22 <<< (4 : Nat)) = _
  rw [h.sp,h.idx]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp [row,Wait.arrayBase,Wait.arrayOffset,Wait.stride,profile,plus,BitVec.add_assoc]

end Quic.ShellTime.ARM64.WaitProof
