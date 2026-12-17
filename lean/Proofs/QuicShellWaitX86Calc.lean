import Proofs.QuicShellWaitX86Return
import Proofs.QuicShellClockMicros
import Proofs.QuicShellClockX86Calc
import Proofs.QuicShellWaitX86Mac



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




theorem divideTime (x d : Word) :
    x / d = BitVec.ofNat 64 (x.toNat / d.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]


theorem readLinux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (sample : Monotonic .linux) (now : Word) (input : FirstLinux p s w sample u)
    (value : sample.read = some now) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.readPlan p .linuxX86) t ∧
      Armed .linux p s w t ∧ t.rip = plus p.entry 74 ∧
      t.regs.rcx = now := by
  obtain ⟨h,initPC,ts,secs,nanos,read⟩ := input
  have eq := Option.some.inj (read.symm.trans value)
  have g := e.geometry
  let t1 := op48694c243040420f00 u
  have pc0 : u.rip = plus p.entry 46 := initPC
  have ev0 : observe u ⟨.imulr .q .rcx (.mem {base := some .rsp, disp := 48}) (some 1000000), 9⟩ = ⟨plus p.entry 46,9,Operand.data .wait .linuxX86 p (.frame .read 48 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,h.sp,profile]
  let t2 := op488b442438 t1
  have pc1 : t1.rip = plus p.entry 55 := by
    change u.rip+9 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩ = ⟨plus p.entry 55,5,Operand.data .wait .linuxX86 p (.frame .read 56 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,show t1.regs.rsp = u.regs.rsp from rfl,h.sp,profile]
  let t3 := op31d2 t2
  have pc2 : t2.rip = plus p.entry 60 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ = ⟨plus p.entry 60,2,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op41b8e8030000 t3
  have pc3 : t3.rip = plus p.entry 62 := by
    change t2.rip+2 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.mov .d (.reg .r8) (.imm 1000), 6⟩ = ⟨plus p.entry 62,6,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op49f7f0 t4
  have pc4 : t4.rip = plus p.entry 68 := by
    change t3.rip+6 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.muldiv .div .q (.reg .r8), 3⟩ = ⟨plus p.entry 68,3,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op4801c1 t5
  have pc5 : t5.rip = plus p.entry 71 := by
    change t4.rip+3 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.bin .add .q (.reg .rcx) (.reg .rax), 3⟩ = ⟨plus p.entry 71,3,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.rip = plus p.entry 74 := by
    change t5.rip+3 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 46 9 (.frame .read 48 8),cpu .wait .linuxX86 p 55 5 (.frame .read 56 8),cpu .wait .linuxX86 p 60 2 .none,cpu .wait .linuxX86 p 62 6 .none,cpu .wait .linuxX86 p 68 3 .none,cpu .wait .linuxX86 p 71 3 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad 46 9 (by decide) (by decide) (by decide)
      ⟨.imulr .q .rcx (.mem {base := some .rsp, disp := 48}) (some 1000000), 9⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op48694c243040420f00_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 55 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488b442438_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 60 2 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op31d2_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 62 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.imm 1000), 6⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op41b8e8030000_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 68 3 (by decide) (by decide) (by decide)
      ⟨.muldiv .div .q (.reg .r8), 3⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op49f7f0_eq t4 h.live ⟨_,divideLow _ 1000 (by decide)⟩]
    refine congrStep (bodyStep (t := t5) e h.broad 71 3 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rcx) (.reg .rax), 3⟩ (by rfl) pc5 h.live ?_) ev5
    rw [op4801c1_eq t5 h.live]
    exact .nil _
  refine ⟨t6,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,loc,?_⟩
  change (Value.imulPair .q (u.mem.readSize .q (u.regs.rsp+48)) 1000000).1 +
    ((Value.divPairU .q 0 (u.mem.readSize .q (u.regs.rsp+56)) 1000).getD (0,0)).1 = now
  rw [scaled,divideLow _ 1000 (by decide),Option.getD_some,h.sp,
    show p.frame .wait (profile .linux)+48 = Wait.scratch .linuxX86 p by rfl,
    show p.frame .wait (profile .linux)+56 = Wait.scratch .linuxX86 p+8 by simp [Wait.scratch,Wait.arrayOffset,plus,profile,BitVec.add_assoc],
    secs,nanos]
  exact (Clock.microsCalc ts.seconds ts.nanos).trans eq

theorem readMac {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (sample : Monotonic .macos) (now : Word) (input : FirstMac p s w sample u)
    (value : sample.read = some now) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.readPlan p .macosX86) t ∧
      Armed .macos p s w t ∧ t.rip = plus p.entry 45 ∧
      t.regs.rax = now := by
  obtain ⟨h,initPC,rfl⟩ := input
  rw [Monotonic.read] at value
  split at value
  · contradiction
  have eq := Option.some.inj value
  let t1 := op31d2 u
  have pc0 : u.rip = plus p.entry 35 := initPC
  have ev0 : observe u ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ = ⟨plus p.entry 35,2,Operand.data .wait .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opb9e8030000 t1
  have pc1 : t1.rip = plus p.entry 37 := by
    change u.rip+2 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rcx) (.imm 1000), 5⟩ = ⟨plus p.entry 37,5,Operand.data .wait .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op48f7f1 t2
  have pc2 : t2.rip = plus p.entry 42 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.muldiv .div .q (.reg .rcx), 3⟩ = ⟨plus p.entry 42,3,Operand.data .wait .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.rip = plus p.entry 45 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 35 2 .none,cpu .wait .macosX86 p 37 5 .none,cpu .wait .macosX86 p 42 3 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 35 2 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op31d2_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 37 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rcx) (.imm 1000), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opb9e8030000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 42 3 (by decide) (by decide) (by decide)
      ⟨.muldiv .div .q (.reg .rcx), 3⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48f7f1_eq t2 h.live ⟨_,divideLow _ 1000 (by decide)⟩]
    exact .nil _
  refine ⟨t3,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,loc,?_⟩
  change ((Value.divPairU .q 0 u.regs.rax 1000).getD (0,0)).1 = now
  rw [divideLow _ 1000 (by decide),Option.getD_some]
  exact (divideTime u.regs.rax 1000).trans eq

end Quic.ShellTime.X86_64.WaitProof
