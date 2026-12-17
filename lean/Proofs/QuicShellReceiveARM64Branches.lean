import Proofs.QuicShellReceiveARM64Cursor
import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive.ARM64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

theorem subCs (a b : Word) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have ha := a.isLt
  have hb := b.isLt
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega


theorem indexAddr (arg id : Word) (small : id.toNat < 4) :
    arg + id * 40 + 16 = plus arg (16+40*id.toNat) := by
  have values : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 := by
    simp only [← BitVec.toNat_inj]
    simp
    omega
  rcases values with rfl|rfl|rfl|rfl <;> rw [BitVec.add_assoc] <;> rfl

structure Selected (os : OS) (p : Key) (s : State) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (t : State) : Prop
    extends LoopState os p s w past i off 64 t where
  handle : reg t 22 = fd

theorem endTest_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s)
    (input : Inputs (platform .linuxArm) ((model .linux).reader s) p w)
    (h : LoopState .linux p s w past i off 40 u)
    (ord : i = w.sockets.length) :
    ∃ t, Segment (engine .linux p env) p.ret u (testPlan p .linuxArm) t ∧
      LoopState .linux p s w past i off 212 t := by
  have g := e.geometry
  have count : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have small := input.valid.1
  have can : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [h.ctx]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8) (by change 8+8 ≤ 176;decide) (by decide)))
  have ctx := h.ctx
  simp [reg, RegFile.read] at ctx
  let t1 := opf9400669 u
  have pc0 : u.pc = plus p.entry 40 := h.pc
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 40,4,Operand.data .receive .linuxArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,RegFile.read,ctx]
  let t2 := opeb0902bf t1
  have pc1 : t1.pc = plus p.entry 44 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) = ⟨plus p.entry 44,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 48 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxArm p 40 4 (.buffer .read 8 8),cpu .receive .linuxArm p 44 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨10,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400669_eq _ u can]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨11,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opeb0902bf_eq _ t1]
    exact .nil _
  have test : ConditionHolds .CS t2.pstate = true := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 21) (~~~(u.mem.read64 (reg u 19+8))) true).2 = true
    rw [subCs,count,h.index]
    simp only [BitVec.toNat_ofNat,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : State := {t2 with pc := plus p.entry 212}
  have moved : op54000522 t2 = jump := by
    unfold op54000522
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p env) p.ret t2 [cpu .receive .linuxArm p 48 4 .none] jump := by
    have ev : observe t2 (.bCond .CS 164) = ⟨plus p.entry 48,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨12,by decide⟩
      (.bCond .CS 164) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op54000522_eq _ t2,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem liveTest_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s)
    (input : Inputs (platform .linuxArm) ((model .linux).reader s) p w)
    (h : LoopState .linux p s w past i off 40 u)
    (ord : i < w.sockets.length) :
    ∃ t, Segment (engine .linux p env) p.ret u (testPlan p .linuxArm) t ∧
      LoopState .linux p s w past i off 52 t := by
  have g := e.geometry
  have count : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have small := input.valid.1
  have can : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [h.ctx]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8) (by change 8+8 ≤ 176;decide) (by decide)))
  have ctx := h.ctx
  simp [reg, RegFile.read] at ctx
  let t1 := opf9400669 u
  have pc0 : u.pc = plus p.entry 40 := h.pc
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 40,4,Operand.data .receive .linuxArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,RegFile.read,ctx]
  let t2 := opeb0902bf t1
  have pc1 : t1.pc = plus p.entry 44 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) = ⟨plus p.entry 44,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 48 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxArm p 40 4 (.buffer .read 8 8),cpu .receive .linuxArm p 44 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨10,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400669_eq _ u can]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨11,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opeb0902bf_eq _ t1]
    exact .nil _
  have test : ConditionHolds .CS t2.pstate = false := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 21) (~~~(u.mem.read64 (reg u 19+8))) true).2 = false
    rw [subCs,count,h.index]
    simp only [BitVec.toNat_ofNat,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : State := {t2 with pc := plus p.entry 52}
  have moved : op54000522 t2 = jump := by
    unfold op54000522
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p env) p.ret t2 [cpu .receive .linuxArm p 48 4 .none] jump := by
    have ev : observe t2 (.bCond .CS 164) = ⟨plus p.entry 48,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨12,by decide⟩
      (.bCond .CS 164) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op54000522_eq _ t2,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem select_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s)
    (input : Inputs (platform .linuxArm) ((model .linux).reader s) p w)
    (h : LoopState .linux p s w past i off 52 u)
    (hit : w.sockets[i]? = some fd) :
    ∃ t, Segment (engine .linux p env) p.ret u (selectPlan p i .linuxArm) t ∧
      Selected .linux p s w past i off fd t := by
  have g := e.geometry
  have bound := input.valid.1
  have hi := List.getElem?_eq_some_iff.mp hit
  obtain ⟨lt,eq⟩ := hi
  have word := input.handles _ lt
  rw [eq] at word
  have nat : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have addr : reg u 19 + reg u 21 * 40 + 16 = plus p.arg (16+40*i) := by
    rw [h.ctx,h.index,indexAddr _ _ (by omega),nat]
  have descriptor : u.mem.read64 (reg u 19 + reg u 21 * 40 + 16) = fd := by
    rw [addr]
    exact (contextWord g h.broad (by omega)).trans (Option.some.inj word)
  have can : u.mem.canRead (reg u 19 + reg u 21 * 40 + 16) 8 = true := by
    rw [addr]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 16+40*i)
      (w := 8) (by change _ ≤ 176;omega) (by decide)))
  let t1 := opd280050a u
  have pc0 : u.pc = plus p.entry 52 := h.pc
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 10) 40 0) = ⟨plus p.entry 52,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op9b0a4ea9 t1
  have pc1 : t1.pc = plus p.entry 56 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 21) (.gpr 10) (.gpr 19)) = ⟨plus p.entry 56,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf9400936 t2
  have pc2 : t2.pc = plus p.entry 60 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 9) 16)) = ⟨plus p.entry 60,4,Operand.data .receive .linuxArm p (.buffer .read (16+40*i) 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes]
    exact addr
  have loc : t3.pc = plus p.entry 64 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxArm p 52 4 .none,cpu .receive .linuxArm p 56 4 .none,cpu .receive .linuxArm p 60 4 (.buffer .read (16+40*i) 8)] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨13,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 40 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd280050a_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨14,by decide⟩
      (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 21) (.gpr 10) (.gpr 19)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op9b0a4ea9_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨15,by decide⟩
      (.ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 9) 16)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf9400936_eq _ t2 can]
    exact .nil _
  exact ⟨t3,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,h.ctx,h.list,h.index,h.log⟩,descriptor⟩⟩


theorem endTest_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s)
    (input : Inputs (platform .macosArm) ((model .macos).reader s) p w)
    (h : LoopState .macos p s w past i off 40 u)
    (ord : i = w.sockets.length) :
    ∃ t, Segment (engine .macos p env) p.ret u (testPlan p .macosArm) t ∧
      LoopState .macos p s w past i off 204 t := by
  have g := e.geometry
  have count : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have small := input.valid.1
  have can : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [h.ctx]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8) (by change 8+8 ≤ 176;decide) (by decide)))
  have ctx := h.ctx
  simp [reg, RegFile.read] at ctx
  let t1 := opf9400669 u
  have pc0 : u.pc = plus p.entry 40 := h.pc
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 40,4,Operand.data .receive .macosArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,RegFile.read,ctx]
  let t2 := opeb0902bf t1
  have pc1 : t1.pc = plus p.entry 44 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) = ⟨plus p.entry 44,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 48 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosArm p 40 4 (.buffer .read 8 8),cpu .receive .macosArm p 44 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨10,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400669_eq _ u can]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨11,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opeb0902bf_eq _ t1]
    exact .nil _
  have test : ConditionHolds .CS t2.pstate = true := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 21) (~~~(u.mem.read64 (reg u 19+8))) true).2 = true
    rw [subCs,count,h.index]
    simp only [BitVec.toNat_ofNat,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : State := {t2 with pc := plus p.entry 204}
  have moved : op540004e2 t2 = jump := by
    unfold op540004e2
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret t2 [cpu .receive .macosArm p 48 4 .none] jump := by
    have ev : observe t2 (.bCond .CS 156) = ⟨plus p.entry 48,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨12,by decide⟩
      (.bCond .CS 156) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op540004e2_eq _ t2,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem liveTest_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s)
    (input : Inputs (platform .macosArm) ((model .macos).reader s) p w)
    (h : LoopState .macos p s w past i off 40 u)
    (ord : i < w.sockets.length) :
    ∃ t, Segment (engine .macos p env) p.ret u (testPlan p .macosArm) t ∧
      LoopState .macos p s w past i off 52 t := by
  have g := e.geometry
  have count : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have small := input.valid.1
  have can : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [h.ctx]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8) (by change 8+8 ≤ 176;decide) (by decide)))
  have ctx := h.ctx
  simp [reg, RegFile.read] at ctx
  let t1 := opf9400669 u
  have pc0 : u.pc = plus p.entry 40 := h.pc
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 40,4,Operand.data .receive .macosArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,RegFile.read,ctx]
  let t2 := opeb0902bf t1
  have pc1 : t1.pc = plus p.entry 44 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) = ⟨plus p.entry 44,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 48 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosArm p 40 4 (.buffer .read 8 8),cpu .receive .macosArm p 44 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨10,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400669_eq _ u can]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨11,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opeb0902bf_eq _ t1]
    exact .nil _
  have test : ConditionHolds .CS t2.pstate = false := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 21) (~~~(u.mem.read64 (reg u 19+8))) true).2 = false
    rw [subCs,count,h.index]
    simp only [BitVec.toNat_ofNat,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : State := {t2 with pc := plus p.entry 52}
  have moved : op540004e2 t2 = jump := by
    unfold op540004e2
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret t2 [cpu .receive .macosArm p 48 4 .none] jump := by
    have ev : observe t2 (.bCond .CS 156) = ⟨plus p.entry 48,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨12,by decide⟩
      (.bCond .CS 156) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op540004e2_eq _ t2,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem select_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s)
    (input : Inputs (platform .macosArm) ((model .macos).reader s) p w)
    (h : LoopState .macos p s w past i off 52 u)
    (hit : w.sockets[i]? = some fd) :
    ∃ t, Segment (engine .macos p env) p.ret u (selectPlan p i .macosArm) t ∧
      Selected .macos p s w past i off fd t := by
  have g := e.geometry
  have bound := input.valid.1
  have hi := List.getElem?_eq_some_iff.mp hit
  obtain ⟨lt,eq⟩ := hi
  have word := input.handles _ lt
  rw [eq] at word
  have nat : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have addr : reg u 19 + reg u 21 * 40 + 16 = plus p.arg (16+40*i) := by
    rw [h.ctx,h.index,indexAddr _ _ (by omega),nat]
  have descriptor : u.mem.read64 (reg u 19 + reg u 21 * 40 + 16) = fd := by
    rw [addr]
    exact (contextWord g h.broad (by omega)).trans (Option.some.inj word)
  have can : u.mem.canRead (reg u 19 + reg u 21 * 40 + 16) 8 = true := by
    rw [addr]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 16+40*i)
      (w := 8) (by change _ ≤ 176;omega) (by decide)))
  let t1 := opd280050a u
  have pc0 : u.pc = plus p.entry 52 := h.pc
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 10) 40 0) = ⟨plus p.entry 52,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op9b0a4ea9 t1
  have pc1 : t1.pc = plus p.entry 56 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 21) (.gpr 10) (.gpr 19)) = ⟨plus p.entry 56,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf9400936 t2
  have pc2 : t2.pc = plus p.entry 60 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 9) 16)) = ⟨plus p.entry 60,4,Operand.data .receive .macosArm p (.buffer .read (16+40*i) 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes]
    exact addr
  have loc : t3.pc = plus p.entry 64 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosArm p 52 4 .none,cpu .receive .macosArm p 56 4 .none,cpu .receive .macosArm p 60 4 (.buffer .read (16+40*i) 8)] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨13,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 40 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd280050a_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨14,by decide⟩
      (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 21) (.gpr 10) (.gpr 19)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op9b0a4ea9_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨15,by decide⟩
      (.ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 9) 16)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf9400936_eq _ t2 can]
    exact .nil _
  exact ⟨t3,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,h.ctx,h.list,h.index,h.log⟩,descriptor⟩⟩


theorem endTest_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s)
    (input : Inputs (platform .windowsArm) ((model .windows).reader s) p w)
    (h : LoopState .windows p s w past i off 40 u)
    (ord : i = w.sockets.length) :
    ∃ t, Segment (engine .windows p env) p.ret u (testPlan p .windowsArm) t ∧
      LoopState .windows p s w past i off 212 t := by
  have g := e.geometry
  have count : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have small := input.valid.1
  have can : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [h.ctx]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8) (by change 8+8 ≤ 176;decide) (by decide)))
  have ctx := h.ctx
  simp [reg, RegFile.read] at ctx
  let t1 := opf9400669 u
  have pc0 : u.pc = plus p.entry 40 := h.pc
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 40,4,Operand.data .receive .windowsArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,RegFile.read,ctx]
  let t2 := opeb0902bf t1
  have pc1 : t1.pc = plus p.entry 44 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) = ⟨plus p.entry 44,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 48 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsArm p 40 4 (.buffer .read 8 8),cpu .receive .windowsArm p 44 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨10,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400669_eq _ u can]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨11,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opeb0902bf_eq _ t1]
    exact .nil _
  have test : ConditionHolds .CS t2.pstate = true := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 21) (~~~(u.mem.read64 (reg u 19+8))) true).2 = true
    rw [subCs,count,h.index]
    simp only [BitVec.toNat_ofNat,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : State := {t2 with pc := plus p.entry 212}
  have moved : op54000522 t2 = jump := by
    unfold op54000522
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret t2 [cpu .receive .windowsArm p 48 4 .none] jump := by
    have ev : observe t2 (.bCond .CS 164) = ⟨plus p.entry 48,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨12,by decide⟩
      (.bCond .CS 164) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op54000522_eq _ t2,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem liveTest_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s)
    (input : Inputs (platform .windowsArm) ((model .windows).reader s) p w)
    (h : LoopState .windows p s w past i off 40 u)
    (ord : i < w.sockets.length) :
    ∃ t, Segment (engine .windows p env) p.ret u (testPlan p .windowsArm) t ∧
      LoopState .windows p s w past i off 52 t := by
  have g := e.geometry
  have count : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have small := input.valid.1
  have can : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [h.ctx]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8) (by change 8+8 ≤ 176;decide) (by decide)))
  have ctx := h.ctx
  simp [reg, RegFile.read] at ctx
  let t1 := opf9400669 u
  have pc0 : u.pc = plus p.entry 40 := h.pc
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 40,4,Operand.data .receive .windowsArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,RegFile.read,ctx]
  let t2 := opeb0902bf t1
  have pc1 : t1.pc = plus p.entry 44 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) = ⟨plus p.entry 44,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 48 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsArm p 40 4 (.buffer .read 8 8),cpu .receive .windowsArm p 44 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨10,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400669_eq _ u can]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨11,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opeb0902bf_eq _ t1]
    exact .nil _
  have test : ConditionHolds .CS t2.pstate = false := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 21) (~~~(u.mem.read64 (reg u 19+8))) true).2 = false
    rw [subCs,count,h.index]
    simp only [BitVec.toNat_ofNat,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : State := {t2 with pc := plus p.entry 52}
  have moved : op54000522 t2 = jump := by
    unfold op54000522
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret t2 [cpu .receive .windowsArm p 48 4 .none] jump := by
    have ev : observe t2 (.bCond .CS 164) = ⟨plus p.entry 48,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨12,by decide⟩
      (.bCond .CS 164) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op54000522_eq _ t2,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem select_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s)
    (input : Inputs (platform .windowsArm) ((model .windows).reader s) p w)
    (h : LoopState .windows p s w past i off 52 u)
    (hit : w.sockets[i]? = some fd) :
    ∃ t, Segment (engine .windows p env) p.ret u (selectPlan p i .windowsArm) t ∧
      Selected .windows p s w past i off fd t := by
  have g := e.geometry
  have bound := input.valid.1
  have hi := List.getElem?_eq_some_iff.mp hit
  obtain ⟨lt,eq⟩ := hi
  have word := input.handles _ lt
  rw [eq] at word
  have nat : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have addr : reg u 19 + reg u 21 * 40 + 16 = plus p.arg (16+40*i) := by
    rw [h.ctx,h.index,indexAddr _ _ (by omega),nat]
  have descriptor : u.mem.read64 (reg u 19 + reg u 21 * 40 + 16) = fd := by
    rw [addr]
    exact (contextWord g h.broad (by omega)).trans (Option.some.inj word)
  have can : u.mem.canRead (reg u 19 + reg u 21 * 40 + 16) 8 = true := by
    rw [addr]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 16+40*i)
      (w := 8) (by change _ ≤ 176;omega) (by decide)))
  let t1 := opd280050a u
  have pc0 : u.pc = plus p.entry 52 := h.pc
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 10) 40 0) = ⟨plus p.entry 52,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op9b0a4ea9 t1
  have pc1 : t1.pc = plus p.entry 56 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 21) (.gpr 10) (.gpr 19)) = ⟨plus p.entry 56,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf9400936 t2
  have pc2 : t2.pc = plus p.entry 60 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 9) 16)) = ⟨plus p.entry 60,4,Operand.data .receive .windowsArm p (.buffer .read (16+40*i) 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes]
    exact addr
  have loc : t3.pc = plus p.entry 64 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsArm p 52 4 .none,cpu .receive .windowsArm p 56 4 .none,cpu .receive .windowsArm p 60 4 (.buffer .read (16+40*i) 8)] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨13,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 40 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd280050a_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨14,by decide⟩
      (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 21) (.gpr 10) (.gpr 19)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op9b0a4ea9_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨15,by decide⟩
      (.ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 9) 16)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf9400936_eq _ t2 can]
    exact .nil _
  exact ⟨t3,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,h.ctx,h.list,h.index,h.log⟩,descriptor⟩⟩


end Quic.ShellUDP.Receive.ARM64.ReceiveProof
