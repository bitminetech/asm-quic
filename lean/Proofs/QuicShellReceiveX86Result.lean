import Proofs.QuicShellReceiveX86Status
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

structure Payload (os : OS) (p : Key) (s : Cpu) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (d : Datagram) (loc : Nat) (t : Cpu) : Prop
    extends LoopState os p s w past i off loc t where
  hit : w.sockets[i]? = some fd
  handle : t.regs.r13 = fd
  ptr : t.regs.r14 = plus p.list off
  room : off+2112 ≤ p.extent
  result : outcome os p off fd (.received d) t

theorem failed_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s)
    (h : Responded .linux p s w past i off fd .error u) :
    ∃ t, Segment (engine .linux p env) p.ret u (resultPlan p .linuxX86 ++ failedPlan p .linuxX86) t ∧
      Cursor .linux p s w (extended past i off fd .error) (i+1) off true t := by
  have g := e.geometry
  have answer : 2^64-4095 ≤ u.regs.rax.toNat := h.result
  let t1 := op483d01f0ffff u
  have pc0 : u.rip = plus p.entry 112 := h.pc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ = ⟨plus p.entry 112,6,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 118 := by
    change u.rip+6 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxX86 p 112 6 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 112 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op483d01f0ffff_eq u h.live]
    exact .nil _
  have test : Cc.ae.eval t1.flags = true := by
    change Cc.ae.eval (Flags.sub .q u.regs.rax (-4095) u.flags) = true
    rw [testAE]
    exact decide_eq_true answer
  let jump : Cpu := {t1 with rip := plus p.entry 166}
  have moved : op732e t1 = jump := by
    unfold op732e
    rw [test,loc]
    have valid : canonical (plus p.entry 166) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 166) (w := 1)
        (by change _ ≤ (image .receive .linuxX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 118+2+(46) = plus p.entry 166 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .linux p env) p.ret t1 [cpu .receive .linuxX86 p 118 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 46, 2⟩ = ⟨plus p.entry 118,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 118 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 46, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op732e_eq t1 h.live,moved]
    exact .nil _
  have next : LoopState .linux p s w past i off 166 jump :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩
  obtain ⟨t,tail,atLoop⟩ := next_linux (env := env) e fd next
  exact ⟨t,(run.append edge).append tail,atLoop⟩

theorem payload_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s) {d : Datagram}
    (h : Responded .linux p s w past i off fd (.received d) u) :
    ∃ t, Segment (engine .linux p env) p.ret u (resultPlan p .linuxX86) t ∧
      Payload .linux p s w past i off fd d 120 t := by
  have g := e.geometry
  have answer : u.regs.rax = BitVec.ofNat 64 d.payload.length := h.result.1
  have size := d.fits
  let t1 := op483d01f0ffff u
  have pc0 : u.rip = plus p.entry 112 := h.pc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ = ⟨plus p.entry 112,6,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 118 := by
    change u.rip+6 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxX86 p 112 6 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 112 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op483d01f0ffff_eq u h.live]
    exact .nil _
  have test : Cc.ae.eval t1.flags = false := by
    change Cc.ae.eval (Flags.sub .q u.regs.rax (-4095) u.flags) = false
    rw [testAE]
    rw [answer]
    simp
    <;> omega
  let jump : Cpu := {t1 with rip := plus p.entry 120}
  have moved : op732e t1 = jump := by
    unfold op732e
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p env) p.ret t1 [cpu .receive .linuxX86 p 118 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 46, 2⟩ = ⟨plus p.entry 118,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 118 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 46, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op732e_eq t1 h.live,moved]
    exact .nil _
  have next : LoopState .linux p s w past i off 120 jump :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩
  exact ⟨jump,(run.append edge),⟨next,h.hit,h.handle,h.ptr,h.room,h.result⟩⟩


theorem failed_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s)
    (h : Responded .macos p s w past i off fd .error u) :
    ∃ t, Segment (engine .macos p env) p.ret u (resultPlan p .macosX86 ++ failedPlan p .macosX86) t ∧
      Cursor .macos p s w (extended past i off fd .error) (i+1) off true t := by
  have g := e.geometry
  have answer : u.regs.rax = -1 := h.result
  let t1 := op4885c0 u
  have pc0 : u.rip = plus p.entry 109 := h.pc
  have ev0 : observe u ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ = ⟨plus p.entry 109,3,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 112 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosX86 p 109 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 109 3 (by decide) (by decide) (by decide)
      ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4885c0_eq u h.live]
    exact .nil _
  have test : Cc.s.eval t1.flags = true := by
    change Cc.s.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = true
    rw [macTest]
    rw [answer];decide
  let jump : Cpu := {t1 with rip := plus p.entry 160}
  have moved : op782e t1 = jump := by
    unfold op782e
    rw [test,loc]
    have valid : canonical (plus p.entry 160) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 160) (w := 1)
        (by change _ ≤ (image .receive .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 112+2+(46) = plus p.entry 160 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .receive .macosX86 p 112 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .s 46, 2⟩ = ⟨plus p.entry 112,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 112 2 (by decide) (by decide) (by decide)
      ⟨.jcc .s 46, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op782e_eq t1 h.live,moved]
    exact .nil _
  have next : LoopState .macos p s w past i off 160 jump :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩
  obtain ⟨t,tail,atLoop⟩ := next_macos (env := env) e fd next
  exact ⟨t,(run.append edge).append tail,atLoop⟩

theorem payload_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s) {d : Datagram}
    (h : Responded .macos p s w past i off fd (.received d) u) :
    ∃ t, Segment (engine .macos p env) p.ret u (resultPlan p .macosX86) t ∧
      Payload .macos p s w past i off fd d 114 t := by
  have g := e.geometry
  have answer : u.regs.rax = BitVec.ofNat 64 d.payload.length := h.result.1
  have size := d.fits
  let t1 := op4885c0 u
  have pc0 : u.rip = plus p.entry 109 := h.pc
  have ev0 : observe u ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ = ⟨plus p.entry 109,3,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 112 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosX86 p 109 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 109 3 (by decide) (by decide) (by decide)
      ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4885c0_eq u h.live]
    exact .nil _
  have test : Cc.s.eval t1.flags = false := by
    change Cc.s.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = false
    rw [macTest]
    rw [answer]
    simp
    <;> omega
  let jump : Cpu := {t1 with rip := plus p.entry 114}
  have moved : op782e t1 = jump := by
    unfold op782e
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .receive .macosX86 p 112 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .s 46, 2⟩ = ⟨plus p.entry 112,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 112 2 (by decide) (by decide) (by decide)
      ⟨.jcc .s 46, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op782e_eq t1 h.live,moved]
    exact .nil _
  have next : LoopState .macos p s w past i off 114 jump :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩
  exact ⟨jump,(run.append edge),⟨next,h.hit,h.handle,h.ptr,h.room,h.result⟩⟩


theorem failed_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s)
    (h : Responded .windows p s w past i off fd .error u) :
    ∃ t, Segment (engine .windows p env) p.ret u (resultPlan p .windowsX86 ++ failedPlan p .windowsX86) t ∧
      Cursor .windows p s w (extended past i off fd .error) (i+1) off true t := by
  have g := e.geometry
  have answer : u.regs.rax.setWidth 32 = -1 := h.result
  let t1 := op83f8ff u
  have pc0 : u.rip = plus p.entry 119 := h.pc
  have ev0 : observe u ⟨.bin .cmp .d (.reg .rax) (.imm (-1)), 3⟩ = ⟨plus p.entry 119,3,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 122 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsX86 p 119 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 119 3 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .d (.reg .rax) (.imm (-1)), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op83f8ff_eq u h.live]
    exact .nil _
  have test : Cc.e.eval t1.flags = true := by
    change Cc.e.eval (Flags.sub .d (Value.trunc .d u.regs.rax) (Value.trunc .d (-1)) u.flags) = true
    rw [winTest]
    rw [answer];decide
  let jump : Cpu := {t1 with rip := plus p.entry 176}
  have moved : op7434 t1 = jump := by
    unfold op7434
    rw [test,loc]
    have valid : canonical (plus p.entry 176) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 176) (w := 1)
        (by change _ ≤ (image .receive .windowsX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 122+2+(52) = plus p.entry 176 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .windows p env) p.ret t1 [cpu .receive .windowsX86 p 122 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .e 52, 2⟩ = ⟨plus p.entry 122,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 122 2 (by decide) (by decide) (by decide)
      ⟨.jcc .e 52, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7434_eq t1 h.live,moved]
    exact .nil _
  have next : LoopState .windows p s w past i off 176 jump :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩
  obtain ⟨t,tail,atLoop⟩ := next_windows (env := env) e fd next
  exact ⟨t,(run.append edge).append tail,atLoop⟩

theorem payload_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s) {d : Datagram}
    (h : Responded .windows p s w past i off fd (.received d) u) :
    ∃ t, Segment (engine .windows p env) p.ret u (resultPlan p .windowsX86) t ∧
      Payload .windows p s w past i off fd d 124 t := by
  have g := e.geometry
  have answer : u.regs.rax.setWidth 32 = BitVec.ofNat 32 d.payload.length := h.result.1
  have size := d.fits
  let t1 := op83f8ff u
  have pc0 : u.rip = plus p.entry 119 := h.pc
  have ev0 : observe u ⟨.bin .cmp .d (.reg .rax) (.imm (-1)), 3⟩ = ⟨plus p.entry 119,3,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 122 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsX86 p 119 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 119 3 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .d (.reg .rax) (.imm (-1)), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op83f8ff_eq u h.live]
    exact .nil _
  have test : Cc.e.eval t1.flags = false := by
    change Cc.e.eval (Flags.sub .d (Value.trunc .d u.regs.rax) (Value.trunc .d (-1)) u.flags) = false
    rw [winTest]
    rw [answer,decide_eq_false_iff_not]
    intro eq
    have bad := congrArg BitVec.toNat eq
    change (BitVec.ofNat 32 d.payload.length).toNat = 4294967295 at bad
    rw [BitVec.toNat_ofNat] at bad
    omega
  let jump : Cpu := {t1 with rip := plus p.entry 124}
  have moved : op7434 t1 = jump := by
    unfold op7434
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret t1 [cpu .receive .windowsX86 p 122 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .e 52, 2⟩ = ⟨plus p.entry 122,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 122 2 (by decide) (by decide) (by decide)
      ⟨.jcc .e 52, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7434_eq t1 h.live,moved]
    exact .nil _
  have next : LoopState .windows p s w past i off 124 jump :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩
  exact ⟨jump,(run.append edge),⟨next,h.hit,h.handle,h.ptr,h.room,h.result⟩⟩


end Quic.ShellUDP.Receive.X86_64.ReceiveProof
