import Proofs.QuicShellClockX86Calc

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
set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem Active.afterStore {a v : Word} (h : Active os p s {u with mem := u.mem.writeSize .q a v})
    (m : t.mem = u.mem.writeSize .q a v)
    (live : t.ms = none)
    (sp : t.regs.rsp = u.regs.rsp) (arg : t.regs.rbx = p.arg)
    (keep : t.flags.df = false ∧ t.fsBase = u.fsBase ∧ t.gsBase = u.gsBase ∧ t.mxcsr = u.mxcsr)
    (lin : os = .linux) : Active os p s t := by
  refine ⟨⟨?_,?_,live,sp.trans h.sp,keep.1,keep.2.1.trans h.fs,keep.2.2.1.trans h.gs,?_⟩,
    arg,fun ne => False.elim (ne lin)⟩
  · rw [m];exact h.broad
  · rw [m];exact h.stored
  · rw [keep.2.2.2];exact h.csr

theorem nowOutput {l : Load .linuxX86} (e : Loaded .clock .linux l p s)
    (now : Word) (input : FirstLinux p s now u) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .clock .linuxX86 p 41 8 (.frame .read 0 8),cpu .clock .linuxX86 p 49 5 (.frame .read 8 8),cpu .clock .linuxX86 p 54 2 .none,cpu .clock .linuxX86 p 56 6 .none,cpu .clock .linuxX86 p 62 3 .none,cpu .clock .linuxX86 p 65 3 .none,cpu .clock .linuxX86 p 68 3 (.buffer .write 0 8)] t ∧
      Active .linux p s t ∧ t.rip = plus p.entry 71 ∧ t.mem.readSize .q p.arg = now := by
  obtain ⟨h,initPC,sample,secs,nanos,value⟩ := input
  have g := e.geometry
  let t1 := op48690c2440420f00 u
  have pc0 : u.rip = plus p.entry 41 := initPC
  have ev0 : observe u ⟨.imulr .q .rcx (.mem {base := some .rsp}) (some 1000000), 8⟩ = ⟨plus p.entry 41,8,Operand.data .clock .linuxX86 p (.frame .read 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes] <;> simp [plus,h.sp,profile]
  let t2 := op488b442408 t1
  have pc1 : t1.rip = plus p.entry 49 := by
    change u.rip+8 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ = ⟨plus p.entry 49,5,Operand.data .clock .linuxX86 p (.frame .read 8 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes] <;> simp [plus,h.sp,profile,t1,op48690c2440420f00,Cpu.undefBit]
  let t3 := op31d2 t2
  have pc2 : t2.rip = plus p.entry 54 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ = ⟨plus p.entry 54,2,Operand.data .clock .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op41b8e8030000 t3
  have pc3 : t3.rip = plus p.entry 56 := by
    change t2.rip+2 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.mov .d (.reg .r8) (.imm 1000), 6⟩ = ⟨plus p.entry 56,6,Operand.data .clock .linuxX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op49f7f0 t4
  have pc4 : t4.rip = plus p.entry 62 := by
    change t3.rip+6 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.muldiv .div .q (.reg .r8), 3⟩ = ⟨plus p.entry 62,3,Operand.data .clock .linuxX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op4801c8 t5
  have pc5 : t5.rip = plus p.entry 65 := by
    change t4.rip+3 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩ = ⟨plus p.entry 65,3,Operand.data .clock .linuxX86 p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := op488903 t6
  have pc6 : t6.rip = plus p.entry 68 := by
    change t5.rip+3 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 ⟨.mov .q (.mem {base := some .rbx}) (.reg .rax), 3⟩ = ⟨plus p.entry 68,3,Operand.data .clock .linuxX86 p (.buffer .write 0 8)⟩ := by
    simp [observe,pc6,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes] <;> simp [plus,show t6.regs.rbx = p.arg from h.arg]
  have run : Segment (engine .linux p) p.ret u [cpu .clock .linuxX86 p 41 8 (.frame .read 0 8),cpu .clock .linuxX86 p 49 5 (.frame .read 8 8),cpu .clock .linuxX86 p 54 2 .none,cpu .clock .linuxX86 p 56 6 .none,cpu .clock .linuxX86 p 62 3 .none,cpu .clock .linuxX86 p 65 3 .none,cpu .clock .linuxX86 p 68 3 (.buffer .write 0 8)] t7 := by
    refine congrStep (bodyStep (t := u) e h.broad 41 8 (by decide) (by decide) (by decide)
      ⟨.imulr .q .rcx (.mem {base := some .rsp}) (some 1000000), 8⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op48690c2440420f00_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 49 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488b442408_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 54 2 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op31d2_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 56 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.imm 1000), 6⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op41b8e8030000_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 62 3 (by decide) (by decide) (by decide)
      ⟨.muldiv .div .q (.reg .r8), 3⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op49f7f0_eq t4 h.live ⟨_,divideLow _ 1000 (by decide)⟩]
    refine congrStep (bodyStep (t := t5) e h.broad 65 3 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩ (by rfl) pc5 h.live ?_) ev5
    rw [op4801c8_eq t5 h.live]
    refine congrStep (bodyStep (t := t6) e h.broad 68 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rbx}) (.reg .rax), 3⟩ (by rfl) pc6 h.live ?_) ev6
    rw [op488903_eq t6 h.live]
    exact .nil _
  have out : t7.mem = u.mem.writeSize .q p.arg now := by
    change u.mem.writeSize .q (u.regs.rbx+0)
      (((Value.divPairU .q 0 (u.mem.readSize .q (u.regs.rsp+8)) 1000).getD (0,0)).1 +
       (Value.imulPair .q (u.mem.readSize .q u.regs.rsp) 1000000).1) = _
    have pos : 0 < (1000 : Val).toNat := by decide
    rw [h.arg,h.sp,divideLow _ _ pos,scaled]
    simp [Clock.scratch,plus,profile] at secs nanos
    have n : u.mem.readSize .q (p.frame .clock (profile .linux)+8) =
        BitVec.ofNat 64 sample.nanos.val := nanos
    rw [n,Option.getD_some]
    simp only [profile,secs]
    rw [BitVec.add_comm (_ / _),Clock.microsCalc,value]
    simp [Timespec.micros]
  have loc : t7.rip = plus p.entry 71 := by
    change t6.rip+3 = _
    rw [pc6];simp [plus,BitVec.add_assoc]
  obtain ⟨act,seen⟩ := storeNow g h now
  have final : Active .linux p s t7 :=
    Active.afterStore act out h.live rfl h.arg ⟨h.df,rfl,rfl,rfl⟩ rfl
  exact ⟨t7,run,final,loc,by rw [out];exact seen⟩

theorem unixOutput {l : Load .linuxX86} (e : Loaded .clock .linux l p s)
    (now : Word) (unix : Word) (input : SecondLinux p s now unix u) :
    ∃ t, Segment (engine .linux p) p.ret u (Clock.randomSetupPlan p .linuxX86) t ∧
      Filling .linux p s now unix [] t := by
  obtain ⟨h,initPC,kept,secs⟩ := input
  have g := e.geometry
  let t1 := op488b0424 u
  have pc0 : u.rip = plus p.entry 95 := initPC
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ = ⟨plus p.entry 95,4,Operand.data .clock .linuxX86 p (.frame .read 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes] <;> simp [plus,h.sp,profile]
  let t2 := op48894308 t1
  have pc1 : t1.rip = plus p.entry 99 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩ = ⟨plus p.entry 99,4,Operand.data .clock .linuxX86 p (.buffer .write 8 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes] <;> simp [plus,show t1.regs.rbx = p.arg from h.arg]
  let t3 := op31ed t2
  have pc2 : t2.rip = plus p.entry 103 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩ = ⟨plus p.entry 103,2,Operand.data .clock .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  obtain ⟨act,seen,back⟩ := storeUnix g h unix
  have out : t2.mem = u.mem.writeSize .q (p.arg+8) unix := by
    change u.mem.writeSize .q (u.regs.rbx+8) (u.mem.readSize .q (u.regs.rsp+0)) = _
    rw [h.arg,h.sp]
    simpa [Clock.scratch,plus,profile] using congrArg (u.mem.writeSize .q (p.arg+8)) secs
  have broad2 : Frame .linux p s.mem t2.mem := by rw [out];exact act.broad
  have run : Segment (engine .linux p) p.ret u (Clock.randomSetupPlan p .linuxX86) t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 95 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b0424_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 99 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op48894308_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e broad2 103 2 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op31ed_eq t2 h.live]
    exact .nil _
  have stored : t3.mem = t2.mem := rfl
  have loc : t3.rip = plus p.entry 105 := by
    change t2.rip+2 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have final : Active .linux p s t3 :=
    Active.afterStore act out h.live rfl h.arg ⟨h.df,rfl,rfl,rfl⟩ rfl
  refine ⟨t3,run,⟨final,?_,fun _ => rfl,?_,?_,?_⟩⟩
  · simpa [loopPC] using loc
  · rw [stored,out,back];exact kept
  · rw [stored,out];exact seen
  · intro i hi;cases hi

end Quic.ShellTime.X86_64
