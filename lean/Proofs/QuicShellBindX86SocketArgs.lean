import Proofs.QuicShellBindX86Kernel

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}


open Quic.ShellBind (Report)
variable {r : Report} {d : Option Word} {loc : Nat} {q : Query}

theorem familyRoom (g : Geometry .bind (profile os) p) :
    inside p.request p.input 8 := by
  have hit := inside_offset g.request (d := 0) (w := 8)
    (show 0+8 ≤ 32 by decide) (by decide)
  simpa [Key.request,plus] using hit

theorem familyAt (g : Geometry .bind (profile os) p)
    (input : Inputs (platform (profile os)) ((model os).reader s) p w)
    (broad : Frame os p s.mem u.mem) :
    u.mem.readSize .q (p.input+0) = BitVec.ofNat 64 w.address.family.portableCode := by
  simp only [show p.input + 0 = p.input by simp]
  refine (MemoryFrame.read64 broad _ ?_).trans (Option.some.inj input.family)
  intro j hj hit
  apply (g.requestApart _ (offset_in g.request (familyRoom g) hj)).1
  exact hit.imp_left Or.inl

theorem socketArgs_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (input : Inputs (platform .linuxX86) ((model .linux).reader s) p w)
    (h : Positioned .linux p s u 73 r d) :
    ∃ t, Segment (engine .linux p env) p.ret u
        [cpu .bind .linuxX86 p 73 5 .none,cpu .bind .linuxX86 p 78 5 .none,cpu .bind .linuxX86 p 83 5 (.request 0 8),cpu .bind .linuxX86 p 88 3 .none,cpu .bind .linuxX86 p 91 5 .none,cpu .bind .linuxX86 p 96 2 .none,cpu .bind .linuxX86 p 98 5 .none] t ∧
      Positioned .linux p s t 103 r d ∧
      Arguments .linuxX86 p .kernel (args .linux t) t.mem.read (t.mem.readSize .d)
        (.provider (ShellBind.socket .linux w.address.family)) := by
  have value := familyAt (os := .linux) (u := u) (s := s) e.geometry input h.broad
  have ptr := h.input
  let t1 := opbf02000000 u
  have pc0 : u.rip = plus p.entry 73 := h.here
  have ev0 : observe u ⟨.mov .d (.reg .rdi) (.imm 2), 5⟩ = ⟨plus p.entry 73,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opb80a000000 t1
  have pc1 : t1.rip = plus p.entry 78 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rax) (.imm 10), 5⟩ = ⟨plus p.entry 78,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op48837d0006 t2
  have pc2 : t2.rip = plus p.entry 83 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 6), 5⟩ = ⟨plus p.entry 83,5,Operand.data .bind .linuxX86 p (.request 0 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t2.regs.rbp = p.input from ptr,plus]
  let t4 := op0f44f8 t3
  have pc3 : t3.rip = plus p.entry 88 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.cmov .e .d .rdi (.reg .rax), 3⟩ = ⟨plus p.entry 88,3,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opbe02080800 t4
  have pc4 : t4.rip = plus p.entry 91 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .d (.reg .rsi) (.imm 526338), 5⟩ = ⟨plus p.entry 91,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op31d2 t5
  have pc5 : t5.rip = plus p.entry 96 := by
    change t4.rip+5 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ = ⟨plus p.entry 96,2,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := opb829000000 t6
  have pc6 : t6.rip = plus p.entry 98 := by
    change t5.rip+2 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 ⟨.mov .d (.reg .rax) (.imm 41), 5⟩ = ⟨plus p.entry 98,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  have loc : t7.rip = plus p.entry 103 := by
    change t6.rip+5 = _
    rw [pc6];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 73 5 .none,cpu .bind .linuxX86 p 78 5 .none,cpu .bind .linuxX86 p 83 5 (.request 0 8),cpu .bind .linuxX86 p 88 3 .none,cpu .bind .linuxX86 p 91 5 .none,cpu .bind .linuxX86 p 96 2 .none,cpu .bind .linuxX86 p 98 5 .none] t7 := by
    refine congrStep (bodyStep (t := u) e h.broad 73 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdi) (.imm 2), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opbf02000000_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 78 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 10), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opb80a000000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 83 5 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 6), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48837d0006_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 88 3 (by decide) (by decide) (by decide)
      ⟨.cmov .e .d .rdi (.reg .rax), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op0f44f8_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 91 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rsi) (.imm 526338), 5⟩ (by rfl) pc4 h.live ?_) ev4
    rw [opbe02080800_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e h.broad 96 2 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by rfl) pc5 h.live ?_) ev5
    rw [op31d2_eq t5 h.live]
    refine congrStep (bodyStep (t := t6) e h.broad 98 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 41), 5⟩ (by rfl) pc6 h.live ?_) ev6
    rw [opb829000000_eq t6 h.live]
    exact .nil _
  have domain : t7.regs.rdi =
      BitVec.ofNat 64 (ShellSockaddr.nativeFamily .linux w.address.family) := by
    change (if Cc.e.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+0)) 6 u.flags)
        then Value.trunc .d 10 else Value.trunc .d 2) = _
    rw [ptr,value]
    cases w.address.family <;> simp [Cc.eval,Flags.sub,Flags.subResult,Value.trunc,Value.uval,Size.mask,ShellSockaddr.Family.portableCode,ShellSockaddr.nativeFamily] <;> rfl
  exact ⟨t7,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,⟨rfl,rfl⟩,domain,rfl,rfl⟩

theorem socketArgs_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (input : Inputs (platform .macosX86) ((model .macos).reader s) p w)
    (h : Positioned .macos p s u 73 r d) :
    ∃ t, Segment (engine .macos p env) p.ret u
        [cpu .bind .macosX86 p 73 5 .none,cpu .bind .macosX86 p 78 5 .none,cpu .bind .macosX86 p 83 5 (.request 0 8),cpu .bind .macosX86 p 88 3 .none,cpu .bind .macosX86 p 91 5 .none,cpu .bind .macosX86 p 96 2 .none] t ∧
      Positioned .macos p s t 98 r d ∧
      Arguments .macosX86 p (.api 0) (args .macos t) t.mem.read (t.mem.readSize .d)
        (.provider (ShellBind.socket .macos w.address.family)) := by
  have value := familyAt (os := .macos) (u := u) (s := s) e.geometry input h.broad
  have ptr := h.input
  let t1 := opbf02000000 u
  have pc0 : u.rip = plus p.entry 73 := h.here
  have ev0 : observe u ⟨.mov .d (.reg .rdi) (.imm 2), 5⟩ = ⟨plus p.entry 73,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opb81e000000 t1
  have pc1 : t1.rip = plus p.entry 78 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rax) (.imm 30), 5⟩ = ⟨plus p.entry 78,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op48837d0006 t2
  have pc2 : t2.rip = plus p.entry 83 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 6), 5⟩ = ⟨plus p.entry 83,5,Operand.data .bind .macosX86 p (.request 0 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t2.regs.rbp = p.input from ptr,plus]
  let t4 := op0f44f8 t3
  have pc3 : t3.rip = plus p.entry 88 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.cmov .e .d .rdi (.reg .rax), 3⟩ = ⟨plus p.entry 88,3,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opbe02000000 t4
  have pc4 : t4.rip = plus p.entry 91 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .d (.reg .rsi) (.imm 2), 5⟩ = ⟨plus p.entry 91,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op31d2 t5
  have pc5 : t5.rip = plus p.entry 96 := by
    change t4.rip+5 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ = ⟨plus p.entry 96,2,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.rip = plus p.entry 98 := by
    change t5.rip+2 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 73 5 .none,cpu .bind .macosX86 p 78 5 .none,cpu .bind .macosX86 p 83 5 (.request 0 8),cpu .bind .macosX86 p 88 3 .none,cpu .bind .macosX86 p 91 5 .none,cpu .bind .macosX86 p 96 2 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad 73 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdi) (.imm 2), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opbf02000000_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 78 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 30), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opb81e000000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 83 5 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 6), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48837d0006_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 88 3 (by decide) (by decide) (by decide)
      ⟨.cmov .e .d .rdi (.reg .rax), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op0f44f8_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 91 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rsi) (.imm 2), 5⟩ (by rfl) pc4 h.live ?_) ev4
    rw [opbe02000000_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e h.broad 96 2 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by rfl) pc5 h.live ?_) ev5
    rw [op31d2_eq t5 h.live]
    exact .nil _
  have domain : t6.regs.rdi =
      BitVec.ofNat 64 (ShellSockaddr.nativeFamily .macos w.address.family) := by
    change (if Cc.e.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+0)) 6 u.flags)
        then Value.trunc .d 30 else Value.trunc .d 2) = _
    rw [ptr,value]
    cases w.address.family <;> simp [Cc.eval,Flags.sub,Flags.subResult,Value.trunc,Value.uval,Size.mask,ShellSockaddr.Family.portableCode,ShellSockaddr.nativeFamily] <;> rfl
  exact ⟨t6,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,rfl,domain,rfl,rfl⟩

theorem socketArgs_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (input : Inputs (platform .windowsX86) ((model .windows).reader s) p w)
    (h : Positioned .windows p s u 95 r d) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsX86 p 95 5 .none,cpu .bind .windowsX86 p 100 5 .none,cpu .bind .windowsX86 p 105 5 (.request 0 8),cpu .bind .windowsX86 p 110 3 .none,cpu .bind .windowsX86 p 113 5 .none,cpu .bind .windowsX86 p 118 6 .none] t ∧
      Positioned .windows p s t 124 r d ∧
      Arguments .windowsX86 p (.api 0) (args .windows t) t.mem.read (t.mem.readSize .d)
        (.provider (ShellBind.socket .windows w.address.family)) := by
  have value := familyAt (os := .windows) (u := u) (s := s) e.geometry input h.broad
  have ptr := h.input
  let t1 := opb902000000 u
  have pc0 : u.rip = plus p.entry 95 := h.here
  have ev0 : observe u ⟨.mov .d (.reg .rcx) (.imm 2), 5⟩ = ⟨plus p.entry 95,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opb817000000 t1
  have pc1 : t1.rip = plus p.entry 100 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rax) (.imm 23), 5⟩ = ⟨plus p.entry 100,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op48837d0006 t2
  have pc2 : t2.rip = plus p.entry 105 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 6), 5⟩ = ⟨plus p.entry 105,5,Operand.data .bind .windowsX86 p (.request 0 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t2.regs.rbp = p.input from ptr,plus]
  let t4 := op0f44c8 t3
  have pc3 : t3.rip = plus p.entry 110 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.cmov .e .d .rcx (.reg .rax), 3⟩ = ⟨plus p.entry 110,3,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opba02000000 t4
  have pc4 : t4.rip = plus p.entry 113 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .d (.reg .rdx) (.imm 2), 5⟩ = ⟨plus p.entry 113,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op41b811000000 t5
  have pc5 : t5.rip = plus p.entry 118 := by
    change t4.rip+5 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.mov .d (.reg .r8) (.imm 17), 6⟩ = ⟨plus p.entry 118,6,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.rip = plus p.entry 124 := by
    change t5.rip+6 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 95 5 .none,cpu .bind .windowsX86 p 100 5 .none,cpu .bind .windowsX86 p 105 5 (.request 0 8),cpu .bind .windowsX86 p 110 3 .none,cpu .bind .windowsX86 p 113 5 .none,cpu .bind .windowsX86 p 118 6 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad 95 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rcx) (.imm 2), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb902000000_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 100 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 23), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opb817000000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 105 5 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 6), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48837d0006_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 110 3 (by decide) (by decide) (by decide)
      ⟨.cmov .e .d .rcx (.reg .rax), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op0f44c8_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 113 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdx) (.imm 2), 5⟩ (by rfl) pc4 h.live ?_) ev4
    rw [opba02000000_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e h.broad 118 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.imm 17), 6⟩ (by rfl) pc5 h.live ?_) ev5
    rw [op41b811000000_eq t5 h.live]
    exact .nil _
  have domain : t6.regs.rcx =
      BitVec.ofNat 64 (ShellSockaddr.nativeFamily .windows w.address.family) := by
    change (if Cc.e.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+0)) 6 u.flags)
        then Value.trunc .d 23 else Value.trunc .d 2) = _
    rw [ptr,value]
    cases w.address.family <;> simp [Cc.eval,Flags.sub,Flags.subResult,Value.trunc,Value.uval,Size.mask,ShellSockaddr.Family.portableCode,ShellSockaddr.nativeFamily] <;> rfl
  exact ⟨t6,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,rfl,domain,rfl,rfl⟩

end Quic.ShellUDP.Bind.X86_64.BindProof
