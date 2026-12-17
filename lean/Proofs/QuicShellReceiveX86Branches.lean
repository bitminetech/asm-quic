import Proofs.QuicShellReceiveX86Cursor
import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive.X86_64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

theorem testAE (a b : Word) (f : Flags) :
    Cc.ae.eval (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]

theorem indexAddr (arg id : Word) (small : id.toNat < 4) :
    arg + (Value.imulPair .q id 40).1 + 16 = plus arg (16+40*id.toNat) := by
  have values : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 := by
    simp only [← BitVec.toNat_inj]
    simp
    omega
  rcases values with rfl|rfl|rfl|rfl <;> rw [BitVec.add_assoc] <;> rfl

structure Selected (os : OS) (p : Key) (s : Cpu) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (t : Cpu) : Prop
    extends LoopState os p s w past i off 42 t where
  handle : t.regs.r13 = fd

theorem endTest_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s)
    (input : Inputs (platform .linuxX86) ((model .linux).reader s) p w)
    (h : LoopState .linux p s w past i off 23 u)
    (ord : i = w.sockets.length) :
    ∃ t, Segment (engine .linux p env) p.ret u (testPlan p .linuxX86) t ∧
      LoopState .linux p s w past i off 174 t := by
  have g := e.geometry
  have count : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have small := input.valid.1
  let t1 := op4c3b6308 u
  have pc0 : u.rip = plus p.entry 23 := h.pc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 23,4,Operand.data .receive .linuxX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,h.ctx]
  have loc : t1.rip = plus p.entry 27 := by
    change u.rip+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxX86 p 23 4 (.buffer .read 8 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 23 4 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c3b6308_eq u h.live]
    exact .nil _
  have test : Cc.ae.eval t1.flags = true := by
    change Cc.ae.eval (Flags.sub .q (u.regs.r12) (u.mem.readSize .q (u.regs.rbx+8)) u.flags) = true
    rw [testAE,count,h.index]
    simp only [BitVec.toNat_ofNat,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : Cpu := {t1 with rip := plus p.entry 174}
  have moved : op0f838d000000 t1 = jump := by
    unfold op0f838d000000
    rw [test,loc]
    have valid : canonical (plus p.entry 174) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 174) (w := 1)
        (by change _ ≤ (image .receive .linuxX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 27+6+(141) = plus p.entry 174 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .linux p env) p.ret t1 [cpu .receive .linuxX86 p 27 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 141, 6⟩ = ⟨plus p.entry 27,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 27 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 141, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f838d000000_eq t1 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem liveTest_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s)
    (input : Inputs (platform .linuxX86) ((model .linux).reader s) p w)
    (h : LoopState .linux p s w past i off 23 u)
    (ord : i < w.sockets.length) :
    ∃ t, Segment (engine .linux p env) p.ret u (testPlan p .linuxX86) t ∧
      LoopState .linux p s w past i off 33 t := by
  have g := e.geometry
  have count : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have small := input.valid.1
  let t1 := op4c3b6308 u
  have pc0 : u.rip = plus p.entry 23 := h.pc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 23,4,Operand.data .receive .linuxX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,h.ctx]
  have loc : t1.rip = plus p.entry 27 := by
    change u.rip+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxX86 p 23 4 (.buffer .read 8 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 23 4 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c3b6308_eq u h.live]
    exact .nil _
  have test : Cc.ae.eval t1.flags = false := by
    change Cc.ae.eval (Flags.sub .q (u.regs.r12) (u.mem.readSize .q (u.regs.rbx+8)) u.flags) = false
    rw [testAE,count,h.index]
    simp only [BitVec.toNat_ofNat,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : Cpu := {t1 with rip := plus p.entry 33}
  have moved : op0f838d000000 t1 = jump := by
    unfold op0f838d000000
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p env) p.ret t1 [cpu .receive .linuxX86 p 27 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 141, 6⟩ = ⟨plus p.entry 27,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 27 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 141, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f838d000000_eq t1 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem select_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s)
    (input : Inputs (platform .linuxX86) ((model .linux).reader s) p w)
    (h : LoopState .linux p s w past i off 33 u)
    (hit : w.sockets[i]? = some fd) :
    ∃ t, Segment (engine .linux p env) p.ret u (selectPlan p i .linuxX86) t ∧
      Selected .linux p s w past i off fd t := by
  have g := e.geometry
  have bound := input.valid.1
  have hi := List.getElem?_eq_some_iff.mp hit
  obtain ⟨lt,eq⟩ := hi
  have word := input.handles _ lt
  rw [eq] at word
  have nat : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have addr : u.regs.rbx + (Value.imulPair .q u.regs.r12 40).1 + 16 = plus p.arg (16+40*i) := by
    rw [h.ctx,h.index,indexAddr _ _ (by omega),nat]
  have descriptor : u.mem.readSize .q (u.regs.rbx + (Value.imulPair .q u.regs.r12 40).1 + 16) = fd := by
    rw [addr]
    exact (contextWord g h.broad (by omega)).trans (Option.some.inj word)
  let t1 := op496bc428 u
  have pc0 : u.rip = plus p.entry 33 := h.pc
  have ev0 : observe u ⟨.imulr .q .rax (.reg .r12) (some 40), 4⟩ = ⟨plus p.entry 33,4,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op4c8b6c0310 t1
  have pc1 : t1.rip = plus p.entry 37 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .r13) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ = ⟨plus p.entry 37,5,Operand.data .receive .linuxX86 p (.buffer .read (16+40*i) 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    rw [show Scale.s1.toVal = 1#64 by rfl,BitVec.mul_one]
    exact addr
  have loc : t2.rip = plus p.entry 42 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxX86 p 33 4 .none,cpu .receive .linuxX86 p 37 5 (.buffer .read (16+40*i) 8)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 33 4 (by decide) (by decide) (by decide)
      ⟨.imulr .q .rax (.reg .r12) (some 40), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op496bc428_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 37 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r13) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4c8b6c0310_eq t1 h.live]
    exact .nil _
  exact ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,h.ctx,h.list,h.index,h.log⟩,descriptor⟩⟩


theorem endTest_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s)
    (input : Inputs (platform .macosX86) ((model .macos).reader s) p w)
    (h : LoopState .macos p s w past i off 23 u)
    (ord : i = w.sockets.length) :
    ∃ t, Segment (engine .macos p env) p.ret u (testPlan p .macosX86) t ∧
      LoopState .macos p s w past i off 168 t := by
  have g := e.geometry
  have count : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have small := input.valid.1
  let t1 := op4c3b6308 u
  have pc0 : u.rip = plus p.entry 23 := h.pc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 23,4,Operand.data .receive .macosX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,h.ctx]
  have loc : t1.rip = plus p.entry 27 := by
    change u.rip+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosX86 p 23 4 (.buffer .read 8 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 23 4 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c3b6308_eq u h.live]
    exact .nil _
  have test : Cc.ae.eval t1.flags = true := by
    change Cc.ae.eval (Flags.sub .q (u.regs.r12) (u.mem.readSize .q (u.regs.rbx+8)) u.flags) = true
    rw [testAE,count,h.index]
    simp only [BitVec.toNat_ofNat,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : Cpu := {t1 with rip := plus p.entry 168}
  have moved : op0f8387000000 t1 = jump := by
    unfold op0f8387000000
    rw [test,loc]
    have valid : canonical (plus p.entry 168) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 168) (w := 1)
        (by change _ ≤ (image .receive .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 27+6+(135) = plus p.entry 168 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .receive .macosX86 p 27 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 135, 6⟩ = ⟨plus p.entry 27,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 27 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 135, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f8387000000_eq t1 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem liveTest_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s)
    (input : Inputs (platform .macosX86) ((model .macos).reader s) p w)
    (h : LoopState .macos p s w past i off 23 u)
    (ord : i < w.sockets.length) :
    ∃ t, Segment (engine .macos p env) p.ret u (testPlan p .macosX86) t ∧
      LoopState .macos p s w past i off 33 t := by
  have g := e.geometry
  have count : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have small := input.valid.1
  let t1 := op4c3b6308 u
  have pc0 : u.rip = plus p.entry 23 := h.pc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 23,4,Operand.data .receive .macosX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,h.ctx]
  have loc : t1.rip = plus p.entry 27 := by
    change u.rip+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosX86 p 23 4 (.buffer .read 8 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 23 4 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c3b6308_eq u h.live]
    exact .nil _
  have test : Cc.ae.eval t1.flags = false := by
    change Cc.ae.eval (Flags.sub .q (u.regs.r12) (u.mem.readSize .q (u.regs.rbx+8)) u.flags) = false
    rw [testAE,count,h.index]
    simp only [BitVec.toNat_ofNat,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : Cpu := {t1 with rip := plus p.entry 33}
  have moved : op0f8387000000 t1 = jump := by
    unfold op0f8387000000
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .receive .macosX86 p 27 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 135, 6⟩ = ⟨plus p.entry 27,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 27 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 135, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f8387000000_eq t1 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem select_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s)
    (input : Inputs (platform .macosX86) ((model .macos).reader s) p w)
    (h : LoopState .macos p s w past i off 33 u)
    (hit : w.sockets[i]? = some fd) :
    ∃ t, Segment (engine .macos p env) p.ret u (selectPlan p i .macosX86) t ∧
      Selected .macos p s w past i off fd t := by
  have g := e.geometry
  have bound := input.valid.1
  have hi := List.getElem?_eq_some_iff.mp hit
  obtain ⟨lt,eq⟩ := hi
  have word := input.handles _ lt
  rw [eq] at word
  have nat : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have addr : u.regs.rbx + (Value.imulPair .q u.regs.r12 40).1 + 16 = plus p.arg (16+40*i) := by
    rw [h.ctx,h.index,indexAddr _ _ (by omega),nat]
  have descriptor : u.mem.readSize .q (u.regs.rbx + (Value.imulPair .q u.regs.r12 40).1 + 16) = fd := by
    rw [addr]
    exact (contextWord g h.broad (by omega)).trans (Option.some.inj word)
  let t1 := op496bc428 u
  have pc0 : u.rip = plus p.entry 33 := h.pc
  have ev0 : observe u ⟨.imulr .q .rax (.reg .r12) (some 40), 4⟩ = ⟨plus p.entry 33,4,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op4c8b6c0310 t1
  have pc1 : t1.rip = plus p.entry 37 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .r13) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ = ⟨plus p.entry 37,5,Operand.data .receive .macosX86 p (.buffer .read (16+40*i) 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    rw [show Scale.s1.toVal = 1#64 by rfl,BitVec.mul_one]
    exact addr
  have loc : t2.rip = plus p.entry 42 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosX86 p 33 4 .none,cpu .receive .macosX86 p 37 5 (.buffer .read (16+40*i) 8)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 33 4 (by decide) (by decide) (by decide)
      ⟨.imulr .q .rax (.reg .r12) (some 40), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op496bc428_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 37 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r13) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4c8b6c0310_eq t1 h.live]
    exact .nil _
  exact ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,h.ctx,h.list,h.index,h.log⟩,descriptor⟩⟩


theorem endTest_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s)
    (input : Inputs (platform .windowsX86) ((model .windows).reader s) p w)
    (h : LoopState .windows p s w past i off 23 u)
    (ord : i = w.sockets.length) :
    ∃ t, Segment (engine .windows p env) p.ret u (testPlan p .windowsX86) t ∧
      LoopState .windows p s w past i off 184 t := by
  have g := e.geometry
  have count : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have small := input.valid.1
  let t1 := op4c3b6308 u
  have pc0 : u.rip = plus p.entry 23 := h.pc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 23,4,Operand.data .receive .windowsX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,h.ctx]
  have loc : t1.rip = plus p.entry 27 := by
    change u.rip+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsX86 p 23 4 (.buffer .read 8 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 23 4 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c3b6308_eq u h.live]
    exact .nil _
  have test : Cc.ae.eval t1.flags = true := by
    change Cc.ae.eval (Flags.sub .q (u.regs.r12) (u.mem.readSize .q (u.regs.rbx+8)) u.flags) = true
    rw [testAE,count,h.index]
    simp only [BitVec.toNat_ofNat,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : Cpu := {t1 with rip := plus p.entry 184}
  have moved : op0f8397000000 t1 = jump := by
    unfold op0f8397000000
    rw [test,loc]
    have valid : canonical (plus p.entry 184) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 184) (w := 1)
        (by change _ ≤ (image .receive .windowsX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 27+6+(151) = plus p.entry 184 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .windows p env) p.ret t1 [cpu .receive .windowsX86 p 27 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 151, 6⟩ = ⟨plus p.entry 27,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 27 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 151, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f8397000000_eq t1 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem liveTest_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s)
    (input : Inputs (platform .windowsX86) ((model .windows).reader s) p w)
    (h : LoopState .windows p s w past i off 23 u)
    (ord : i < w.sockets.length) :
    ∃ t, Segment (engine .windows p env) p.ret u (testPlan p .windowsX86) t ∧
      LoopState .windows p s w past i off 33 t := by
  have g := e.geometry
  have count : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx]
    exact (contextWord g h.broad (d := 8) (by decide)).trans (Option.some.inj input.count)
  have small := input.valid.1
  let t1 := op4c3b6308 u
  have pc0 : u.rip = plus p.entry 23 := h.pc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 23,4,Operand.data .receive .windowsX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,h.ctx]
  have loc : t1.rip = plus p.entry 27 := by
    change u.rip+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsX86 p 23 4 (.buffer .read 8 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 23 4 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c3b6308_eq u h.live]
    exact .nil _
  have test : Cc.ae.eval t1.flags = false := by
    change Cc.ae.eval (Flags.sub .q (u.regs.r12) (u.mem.readSize .q (u.regs.rbx+8)) u.flags) = false
    rw [testAE,count,h.index]
    simp only [BitVec.toNat_ofNat,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : Cpu := {t1 with rip := plus p.entry 33}
  have moved : op0f8397000000 t1 = jump := by
    unfold op0f8397000000
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret t1 [cpu .receive .windowsX86 p 27 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 151, 6⟩ = ⟨plus p.entry 27,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 27 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 151, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f8397000000_eq t1 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem select_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s)
    (input : Inputs (platform .windowsX86) ((model .windows).reader s) p w)
    (h : LoopState .windows p s w past i off 33 u)
    (hit : w.sockets[i]? = some fd) :
    ∃ t, Segment (engine .windows p env) p.ret u (selectPlan p i .windowsX86) t ∧
      Selected .windows p s w past i off fd t := by
  have g := e.geometry
  have bound := input.valid.1
  have hi := List.getElem?_eq_some_iff.mp hit
  obtain ⟨lt,eq⟩ := hi
  have word := input.handles _ lt
  rw [eq] at word
  have nat : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have addr : u.regs.rbx + (Value.imulPair .q u.regs.r12 40).1 + 16 = plus p.arg (16+40*i) := by
    rw [h.ctx,h.index,indexAddr _ _ (by omega),nat]
  have descriptor : u.mem.readSize .q (u.regs.rbx + (Value.imulPair .q u.regs.r12 40).1 + 16) = fd := by
    rw [addr]
    exact (contextWord g h.broad (by omega)).trans (Option.some.inj word)
  let t1 := op496bc428 u
  have pc0 : u.rip = plus p.entry 33 := h.pc
  have ev0 : observe u ⟨.imulr .q .rax (.reg .r12) (some 40), 4⟩ = ⟨plus p.entry 33,4,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op4c8b6c0310 t1
  have pc1 : t1.rip = plus p.entry 37 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .r13) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ = ⟨plus p.entry 37,5,Operand.data .receive .windowsX86 p (.buffer .read (16+40*i) 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    rw [show Scale.s1.toVal = 1#64 by rfl,BitVec.mul_one]
    exact addr
  have loc : t2.rip = plus p.entry 42 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsX86 p 33 4 .none,cpu .receive .windowsX86 p 37 5 (.buffer .read (16+40*i) 8)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 33 4 (by decide) (by decide) (by decide)
      ⟨.imulr .q .rax (.reg .r12) (some 40), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op496bc428_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 37 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r13) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4c8b6c0310_eq t1 h.live]
    exact .nil _
  exact ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,h.ctx,h.list,h.index,h.log⟩,descriptor⟩⟩


end Quic.ShellUDP.Receive.X86_64.ReceiveProof
