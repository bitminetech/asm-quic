import Proofs.QuicShellCloseARM64Active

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

theorem prepare_linux {l : Load .linuxArm} (e : Loaded .linux l p s)
    (h : Active .linux p s n i k u)
    (start : u.pc = plus p.entry 44)
    (hi : i < 4) {fd : Word} (input : u.mem.read64 (p.slot i) = fd)
    (valid : fd.toNat < 2^31) :
    ∃ t, Segment (engine .linux p) p.ret u
      [cpu .linuxArm p i 44 4 (.slot .read 0 8),
       cpu .linuxArm p i 48 4 .none] t ∧
      Calling .linux p u t (.close fd) (some ⟨plus p.entry 52,4,[]⟩) := by
  have g := e.geometry
  have broad := h.broad
  have read : u.mem.canRead (reg u 21) 8 = true := by
    rw [h.cursor];exact broad.readable _ _ (e.contextRead _ _ (slotRoom g hi))
  let t1 := opf94002a0 u
  have pc0 : u.pc = plus p.entry 44 := start
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 21) 0)) = ⟨plus p.entry 44,4,Operand.data .linuxArm p i (.slot .read 0 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes] <;> exact h.cursor
  let t2 := opd2800728 t1
  have pc1 : t1.pc = plus p.entry 48 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 8) 57 0) = ⟨plus p.entry 48,4,Operand.data .linuxArm p i .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have arg : reg t2 0 = fd := by
    change u.mem.read64 (reg u 21) = _
    rw [h.cursor];exact input
  have pc : t2.pc = plus p.entry 52 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  obtain ⟨hit,fetch⟩ := fetched (t := t2) e broad e.program (fun _ => Or.inl)
    g.code ⟨13,by decide⟩ (.system false 0) (by rfl) pc
  have gate := syscallGate (s := t2) h.live fetch rfl
  rw [pc,arg] at gate
  refine ⟨t2,?_,?_⟩
  rotate_left
  · refine ⟨(e.gates hit).2.2,gate,⟨h.live,h.sp,?_,⟨pc,rfl⟩,arg,valid⟩,MemoryFrame.refl _ _,
      ?_,rfl,rfl⟩
    · change u.sp.toNat % 16 = 0
      rw [h.sp];exact alignedFrame g
    intro j lo hi
    have ne0 : j ≠ 0#5 := by intro eq;subst j;contradiction
    have ne8 : j ≠ 8#5 := by intro eq;subst j;contradiction
    have ne16 : j ≠ 16#5 := by intro eq;subst j;contradiction
    have ne30 : j ≠ 30#5 := by intro eq;subst j;contradiction
    simp [reg,RegFile.write,RegFile.read,t2,t1,opf94002a0,opd2800728,ne0,ne8,ne16,ne30]
  refine congrStep (bodyStep (t := u) e broad ⟨11,by decide⟩
    (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 21) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [opf94002a0_eq _ u read]
  refine congrStep (bodyStep (t := t1) e broad ⟨12,by decide⟩
    (.moveWide .W64 .MOVZ (.gpr 8) 57 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
  rw [opd2800728_eq _ t1]
  exact .nil _

end Quic.ShellClose.ARM64
