import Proofs.QuicShellClockX86Stamp

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 520000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem divideTime (x d : Word) :
    x / d = BitVec.ofNat 64 (x.toNat / d.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

theorem filetimeSeconds (x : Word) (modern : epoch ≤ x.toNat) :
    (x - 116444736000000000) / 10000000 =
      BitVec.ofNat 64 ((x.toNat-epoch) / 10000000) := by
  have sub : (x-116444736000000000).toNat = x.toNat-epoch := by
    unfold epoch at *
    rw [BitVec.toNat_sub]
    change (2^64 - 116444736000000000 + x.toNat) % 2^64 = _
    omega
  rw [divideTime,sub];rfl

theorem MacFirst.convert {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (now : Word) (input : MacFirst p s now u) :
    ∃ t, Segment (engine .macos p) p.ret u [cpu .clock .macosX86 p 32 2 .none,cpu .clock .macosX86 p 34 5 .none,cpu .clock .macosX86 p 39 3 .none,cpu .clock .macosX86 p 42 3 (.buffer .write 0 8)] t ∧
      Active .macos p s t ∧ t.rip = plus p.entry 45 ∧ t.mem.readSize .q p.arg = now := by
  obtain ⟨h,initPC,val⟩ := input
  have g := e.geometry
  let t1 := op31d2 u
  have pc0 : u.rip = plus p.entry 32 := initPC
  have ev0 : observe u ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ = ⟨plus p.entry 32,2,Operand.data .clock .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opb9e8030000 t1
  have pc1 : t1.rip = plus p.entry 34 := by
    change u.rip+2 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rcx) (.imm 1000), 5⟩ = ⟨plus p.entry 34,5,Operand.data .clock .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op48f7f1 t2
  have pc2 : t2.rip = plus p.entry 39 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.muldiv .div .q (.reg .rcx), 3⟩ = ⟨plus p.entry 39,3,Operand.data .clock .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op488903 t3
  have pc3 : t3.rip = plus p.entry 42 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.mov .q (.mem {base := some .rbx}) (.reg .rax), 3⟩ = ⟨plus p.entry 42,3,Operand.data .clock .macosX86 p (.buffer .write 0 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes] <;> simp [plus,show t3.regs.rbx = p.arg from h.arg]
  have run : Segment (engine .macos p) p.ret u [cpu .clock .macosX86 p 32 2 .none,cpu .clock .macosX86 p 34 5 .none,cpu .clock .macosX86 p 39 3 .none,cpu .clock .macosX86 p 42 3 (.buffer .write 0 8)] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 32 2 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op31d2_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 34 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rcx) (.imm 1000), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opb9e8030000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 39 3 (by decide) (by decide) (by decide)
      ⟨.muldiv .div .q (.reg .rcx), 3⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48f7f1_eq t2 h.live ⟨_,divideLow _ 1000 (by decide)⟩]
    refine congrStep (bodyStep (t := t3) e h.broad 42 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rbx}) (.reg .rax), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op488903_eq t3 h.live]
    exact .nil _
  have result : t3.regs.rax = now := by
    change ((Value.divPairU .q 0 u.regs.rax 1000).getD (0,0)).1 = _
    rw [divideLow _ 1000 (by decide),Option.getD_some]
    rw [divideTime];exact val
  have out : t4.mem = u.mem.writeSize .q p.arg now := by
    change u.mem.writeSize .q (t3.regs.rbx+0) (t3.regs.rax) = _
    rw [show t3.regs.rbx = p.arg from h.arg,result] <;> simp
  have loc : t4.rip = plus p.entry 45 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  obtain ⟨act,seen⟩ := storeNow g h now
  have active : Active .macos p s t4 := by
    refine ⟨⟨?_,?_,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩
    · rw [out];exact act.broad
    · rw [out];exact act.stored
  exact ⟨t4,run,active,loc,by rw [out];exact seen⟩

theorem MacSecond.convert {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (now unix : Word) (input : MacSecond p s now unix u) :
    ∃ t, Segment (engine .macos p) p.ret u (Clock.randomSetupPlan p .macosX86) t ∧
      Filling .macos p s now unix [] t := by
  obtain ⟨h,initPC,kept,val⟩ := input
  have g := e.geometry
  let t1 := op31d2 u
  have pc0 : u.rip = plus p.entry 60 := initPC
  have ev0 : observe u ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ = ⟨plus p.entry 60,2,Operand.data .clock .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opb900ca9a3b t1
  have pc1 : t1.rip = plus p.entry 62 := by
    change u.rip+2 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rcx) (.imm 1000000000), 5⟩ = ⟨plus p.entry 62,5,Operand.data .clock .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op48f7f1 t2
  have pc2 : t2.rip = plus p.entry 67 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.muldiv .div .q (.reg .rcx), 3⟩ = ⟨plus p.entry 67,3,Operand.data .clock .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op48894308 t3
  have pc3 : t3.rip = plus p.entry 70 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩ = ⟨plus p.entry 70,4,Operand.data .clock .macosX86 p (.buffer .write 8 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes] <;> simp [plus,show t3.regs.rbx = p.arg from h.arg]
  have run : Segment (engine .macos p) p.ret u (Clock.randomSetupPlan p .macosX86) t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 60 2 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op31d2_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 62 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rcx) (.imm 1000000000), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opb900ca9a3b_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 67 3 (by decide) (by decide) (by decide)
      ⟨.muldiv .div .q (.reg .rcx), 3⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48f7f1_eq t2 h.live ⟨_,divideLow _ 1000000000 (by decide)⟩]
    refine congrStep (bodyStep (t := t3) e h.broad 70 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op48894308_eq t3 h.live]
    exact .nil _
  have result : t3.regs.rax = unix := by
    change ((Value.divPairU .q 0 u.regs.rax 1000000000).getD (0,0)).1 = _
    rw [divideLow _ 1000000000 (by decide),Option.getD_some]
    rw [divideTime];exact val
  have out : t4.mem = u.mem.writeSize .q (p.arg+8) unix := by
    change u.mem.writeSize .q (t3.regs.rbx+8) (t3.regs.rax) = _
    rw [show t3.regs.rbx = p.arg from h.arg,result] <;> simp
  have loc : t4.rip = plus p.entry 74 := by
    change t3.rip+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  obtain ⟨act,seen,old⟩ := storeUnix g h unix
  have active : Active .macos p s t4 := by
    refine ⟨⟨?_,?_,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩
    · rw [out];exact act.broad
    · rw [out];exact act.stored
  refine ⟨t4,run,⟨active,?_,(fun he => by cases he),?_,?_,?_⟩⟩
  · simpa [loopPC] using loc
  · rw [out,old];exact kept
  · rw [out];exact seen
  · intro i hi;cases hi

theorem WinSecond.convert {l : Load .windowsX86} (e : Loaded .clock .windows l p s)
    (now unix : Word) (input : WinSecond p s now unix u) :
    ∃ t, Segment (engine .windows p) p.ret u (Clock.randomSetupPlan p .windowsX86) t ∧
      Filling .windows p s now unix [] t := by
  obtain ⟨h,initPC,kept,ft,readFT,modern,val⟩ := input
  have g := e.geometry
  let t1 := op488b442420 u
  have pc0 : u.rip = plus p.entry 35 := initPC
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩ = ⟨plus p.entry 35,5,Operand.data .clock .windowsX86 p (.frame .read 32 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes] <;> simp [plus,h.sp,profile]
  let t2 := op48b900803ed5deb19d01 t1
  have pc1 : t1.rip = plus p.entry 40 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .rcx) (.imm 116444736000000000), 10⟩ = ⟨plus p.entry 40,10,Operand.data .clock .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op4829c8 t2
  have pc2 : t2.rip = plus p.entry 50 := by
    change t1.rip+10 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ = ⟨plus p.entry 50,3,Operand.data .clock .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op31d2 t3
  have pc3 : t3.rip = plus p.entry 53 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ = ⟨plus p.entry 53,2,Operand.data .clock .windowsX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opb980969800 t4
  have pc4 : t4.rip = plus p.entry 55 := by
    change t3.rip+2 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .d (.reg .rcx) (.imm 10000000), 5⟩ = ⟨plus p.entry 55,5,Operand.data .clock .windowsX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op48f7f1 t5
  have pc5 : t5.rip = plus p.entry 60 := by
    change t4.rip+5 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.muldiv .div .q (.reg .rcx), 3⟩ = ⟨plus p.entry 60,3,Operand.data .clock .windowsX86 p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := op48894308 t6
  have pc6 : t6.rip = plus p.entry 63 := by
    change t5.rip+3 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩ = ⟨plus p.entry 63,4,Operand.data .clock .windowsX86 p (.buffer .write 8 8)⟩ := by
    simp [observe,pc6,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes] <;> simp [plus,show t6.regs.rbx = p.arg from h.arg]
  have run : Segment (engine .windows p) p.ret u (Clock.randomSetupPlan p .windowsX86) t7 := by
    refine congrStep (bodyStep (t := u) e h.broad 35 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b442420_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 40 10 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.imm 116444736000000000), 10⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op48b900803ed5deb19d01_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 50 3 (by decide) (by decide) (by decide)
      ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4829c8_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 53 2 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op31d2_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 55 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rcx) (.imm 10000000), 5⟩ (by rfl) pc4 h.live ?_) ev4
    rw [opb980969800_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e h.broad 60 3 (by decide) (by decide) (by decide)
      ⟨.muldiv .div .q (.reg .rcx), 3⟩ (by rfl) pc5 h.live ?_) ev5
    rw [op48f7f1_eq t5 h.live ⟨_,divideLow _ 10000000 (by decide)⟩]
    refine congrStep (bodyStep (t := t6) e h.broad 63 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩ (by rfl) pc6 h.live ?_) ev6
    rw [op48894308_eq t6 h.live]
    exact .nil _
  have result : t6.regs.rax = unix := by
    change ((Value.divPairU .q 0 (u.mem.readSize .q (u.regs.rsp+32) - 116444736000000000) 10000000).getD (0,0)).1 = _
    rw [divideLow _ 10000000 (by decide),Option.getD_some]
    have seen : u.mem.readSize .q (u.regs.rsp+32) = ft := by rw [h.sp];exact readFT
    change (u.mem.readSize .q (u.regs.rsp+32) - 116444736000000000) / 10000000 = unix
    rw [seen,filetimeSeconds ft modern,val]
  have out : t7.mem = u.mem.writeSize .q (p.arg+8) unix := by
    change u.mem.writeSize .q (t6.regs.rbx+8) (t6.regs.rax) = _
    rw [show t6.regs.rbx = p.arg from h.arg,result] <;> simp
  have loc : t7.rip = plus p.entry 67 := by
    change t6.rip+4 = _
    rw [pc6];simp [plus,BitVec.add_assoc]
  obtain ⟨act,seen,old⟩ := storeUnix g h unix
  have active : Active .windows p s t7 := by
    refine ⟨⟨?_,?_,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩
    · rw [out];exact act.broad
    · rw [out];exact act.stored
  refine ⟨t7,run,⟨active,?_,(fun he => by cases he),?_,?_,?_⟩⟩
  · simpa [loopPC] using loc
  · rw [out,old];exact kept
  · rw [out];exact seen
  · intro i hi;cases hi
end Quic.ShellTime.X86_64
