import Proofs.QuicShellClockARM64Kernel

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open ClockProof (engine model destination Ready)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


open Quic.ShellClock (Bytes)

theorem askLinux {l : Load .linuxArm} (e : Loaded .clock .linux l p s)
    {now unix : Word} {xs : Bytes} (h : Filling .linux p s now unix xs u)
    (len : xs.length+n = 32) (pos : 0 < n) :
    ∃ t, Segment (engine .linux p) p.ret u (Clock.askPlan p .linuxArm) t ∧
      Active .linux p s t ∧ t.pc = plus p.entry 156 ∧
      Calling .linux p s t .kernel (.entropy (32-n) n) ∧
      destination .linux t .kernel = Clock.remaining p xs.length n ∧
      reg t 20 = BitVec.ofNat 64 xs.length ∧ t.mem = u.mem := by
  have g := e.geometry
  have initPC : u.pc = plus p.entry 124 := by
    simpa [loopPC] using h.pc
  have idx := h.index rfl
  have small : (reg u 20).toNat < 32 := by rw [idx];simp;omega
  have pc0 : u.pc = plus p.entry 124 := initPC
  have ev0 : observe u (.addSubImm .W64 .SUBS .xzr (.gpr 20) 32 false) = ⟨plus p.entry 124,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opf100829f u
  have next0 : t1.pc = plus p.entry 128 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.pc = plus p.entry 128 := next0
  have ev1 : observe t1 (.bCond .CS 48) = ⟨plus p.entry 128,4,[]⟩ := by simp only [observe,pc1]
  have test1 : (ConditionHolds .CS t1.pstate) = false := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 20) (~~~32#64) true).2 = false
    exact beforeLimit _ small
  let t2 : State := {t1 with pc := plus p.entry 132}
  have take1 : op54000182 t1 = t2 := by
    unfold op54000182
    rw [test1,pc1]
    simp [plus,BitVec.add_assoc,t2]
  have next1 : t2.pc = plus p.entry 132 := rfl
  have pc2 : t2.pc = plus p.entry 132 := next1
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 16 false) = ⟨plus p.entry 132,4,[]⟩ := by simp only [observe,pc2]
  let t3 := op91004260 t2
  have next2 : t3.pc = plus p.entry 136 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have pc3 : t3.pc = plus p.entry 136 := next2
  have ev3 : observe t3 (.addSubShift .W64 .ADD (.gpr 0) (.gpr 0) (.gpr 20) .LSL 0) = ⟨plus p.entry 136,4,[]⟩ := by simp only [observe,pc3]
  let t4 := op8b140000 t3
  have next3 : t4.pc = plus p.entry 140 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have pc4 : t4.pc = plus p.entry 140 := next3
  have ev4 : observe t4 (.moveWide .W64 .MOVZ (.gpr 1) 32 0) = ⟨plus p.entry 140,4,[]⟩ := by simp only [observe,pc4]
  let t5 := opd2800401 t4
  have next4 : t5.pc = plus p.entry 144 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have pc5 : t5.pc = plus p.entry 144 := next4
  have ev5 : observe t5 (.addSubShift .W64 .SUB (.gpr 1) (.gpr 1) (.gpr 20) .LSL 0) = ⟨plus p.entry 144,4,[]⟩ := by simp only [observe,pc5]
  let t6 := opcb140021 t5
  have next5 : t6.pc = plus p.entry 148 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have pc6 : t6.pc = plus p.entry 148 := next5
  have ev6 : observe t6 (.moveWide .W64 .MOVZ (.gpr 2) 0 0) = ⟨plus p.entry 148,4,[]⟩ := by simp only [observe,pc6]
  let t7 := opd2800002 t6
  have next6 : t7.pc = plus p.entry 152 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus,BitVec.add_assoc]
  have pc7 : t7.pc = plus p.entry 152 := next6
  have ev7 : observe t7 (.moveWide .W64 .MOVZ (.gpr 8) 278 0) = ⟨plus p.entry 152,4,[]⟩ := by simp only [observe,pc7]
  let t8 := opd28022c8 t7
  have next7 : t8.pc = plus p.entry 156 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u (Clock.askPlan p .linuxArm) t8 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨31,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 20) 32 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf100829f_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨32,by decide⟩
      (.bCond .CS 48) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op54000182_eq _ t1,take1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨33,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 16 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op91004260_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨34,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 0) (.gpr 0) (.gpr 20) .LSL 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op8b140000_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨35,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 1) 32 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opd2800401_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨36,by decide⟩
      (.addSubShift .W64 .SUB (.gpr 1) (.gpr 1) (.gpr 20) .LSL 0) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [opcb140021_eq _ t5]
    refine congrStep (bodyStep (t := t6) e h.broad ⟨37,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 2) 0 0) (by rfl) pc6 h.live (by intro h;cases h) ?_) ev6
    rw [opd2800002_eq _ t6]
    refine congrStep (bodyStep (t := t7) e h.broad ⟨38,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 8) 278 0) (by rfl) pc7 h.live (by intro h;cases h) ?_) ev7
    rw [opd28022c8_eq _ t7]
    exact .nil _
  have active : Active .linux p s t8 := ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,fun ne => False.elim (ne rfl)⟩
  have addr : reg t8 0 = plus p.arg (16+xs.length) := by
    change reg u 19 + 16 + reg u 20 = _
    rw [h.arg,idx,plus,BitVec.ofNat_add]
    rw [BitVec.add_assoc];rfl
  have left : reg t8 1 = BitVec.ofNat 64 n := by
    change 32 - reg u 20 = _
    have eq : (32 : Word) = BitVec.ofNat 64 xs.length + BitVec.ofNat 64 n := by
      rw [← BitVec.ofNat_add,len] <;> rfl
    rw [idx,eq,BitVec.add_comm,BitVec.add_sub_cancel]
  have dst : destination .linux t8 .kernel = Clock.remaining p xs.length n := by
    change Region.mk  (reg t8 0) (reg t8 1).toNat = _
    rw [addr,left,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  have room := Clock.room g (Nat.le_of_eq len) pos
  have ready : Ready .linux p t8 .kernel (.entropy (32-n) n) := by
    rw [show 32-n = xs.length by omega]
    refine ⟨h.live,h.sp,alignedFrame g,?_,?_,len,pos,rfl,rfl,addr,left,rfl⟩
    · change t8.pc+4 = plus p.entry 160
      rw [next7];simp [plus,BitVec.add_assoc]
    · intro _
      rw [dst]
      refine ⟨room.1,(MemoryFrame.writeable active.broad _ _).trans (e.contextWrite rfl _ _ ?_)⟩
      change p.arg.toNat ≤ (plus p.arg (16+xs.length)).toNat ∧
        (plus p.arg (16+xs.length)).toNat+n ≤ p.arg.toNat+48
      rw [Clock.bufferOffset g (by omega)];omega
  exact ⟨t8,run,active,next7,⟨by decide,ready,h.broad,h.stored,h.arg,
    fun ne => False.elim (ne rfl),h.x18,h.vec,h.tp⟩,dst,idx,rfl⟩

end Quic.ShellTime.ARM64
