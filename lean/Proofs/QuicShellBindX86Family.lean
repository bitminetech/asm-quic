import Proofs.QuicShellBindX86Terminal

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
variable {r : Report}

theorem family_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 120 r (some fd))
    (input : Inputs .linux ((model .linux).reader s) p w) :
    ∃ t, Segment (engine .linux p env) p.ret u (familyPlan p .linuxX86) t ∧
      Positioned .linux p s t (if w.address.family = .ipv4 then 174 else 127) r (some fd) := by
  have value := familyAt (os := .linux) (u := u) (s := s) e.geometry input h.broad
  have ptr := h.input
  let t1 := op48837d0006 u
  have pc0 : u.rip = plus p.entry 120 := h.here
  have ev0 : observe u ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 6), 5⟩ = ⟨plus p.entry 120,5,Operand.data .bind .linuxX86 p (.request 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,ptr,plus]
  have loc : t1.rip = plus p.entry 125 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 120 5 (.request 0 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 120 5 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 6), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op48837d0006_eq u h.live]
    exact .nil _
  generalize test : decide (w.address.family = .ipv4) = bad
  have cond : Cc.ne.eval t1.flags = bad := by
    rw [← test]
    change Cc.ne.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+0)) 6 u.flags) = _
    rw [ptr,value]
    cases w.address.family <;> rfl
  let jump := {t1 with rip := plus p.entry (if bad then 174 else 127)}
  have moved : op752f t1 = jump := by
    unfold op752f
    rw [cond,loc]
    have valid : canonical (plus p.entry 174) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 174) (w := 1)
        (by change _ ≤ (image .bind .linuxX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 125+2+(47) = plus p.entry 174 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .linux p env) p.ret t1 [cpu .bind .linuxX86 p 125 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .ne 47, 2⟩ = ⟨plus p.entry 125,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 125 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 47, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op752f_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry (if w.address.family = .ipv4 then 174 else 127) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩⟩

theorem family_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 224 r (some fd))
    (input : Inputs .macos ((model .macos).reader s) p w) :
    ∃ t, Segment (engine .macos p env) p.ret u (familyPlan p .macosX86) t ∧
      Positioned .macos p s t (if w.address.family = .ipv4 then 276 else 231) r (some fd) := by
  have value := familyAt (os := .macos) (u := u) (s := s) e.geometry input h.broad
  have ptr := h.input
  let t1 := op48837d0006 u
  have pc0 : u.rip = plus p.entry 224 := h.here
  have ev0 : observe u ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 6), 5⟩ = ⟨plus p.entry 224,5,Operand.data .bind .macosX86 p (.request 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,ptr,plus]
  have loc : t1.rip = plus p.entry 229 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 224 5 (.request 0 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 224 5 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 6), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op48837d0006_eq u h.live]
    exact .nil _
  generalize test : decide (w.address.family = .ipv4) = bad
  have cond : Cc.ne.eval t1.flags = bad := by
    rw [← test]
    change Cc.ne.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+0)) 6 u.flags) = _
    rw [ptr,value]
    cases w.address.family <;> rfl
  let jump := {t1 with rip := plus p.entry (if bad then 276 else 231)}
  have moved : op752d t1 = jump := by
    unfold op752d
    rw [cond,loc]
    have valid : canonical (plus p.entry 276) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 276) (w := 1)
        (by change _ ≤ (image .bind .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 229+2+(45) = plus p.entry 276 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .bind .macosX86 p 229 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .ne 45, 2⟩ = ⟨plus p.entry 229,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 229 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 45, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op752d_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry (if w.address.family = .ipv4 then 276 else 231) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩⟩

theorem family_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 196 r (some fd))
    (input : Inputs .windows ((model .windows).reader s) p w) :
    ∃ t, Segment (engine .windows p env) p.ret u (familyPlan p .windowsX86) t ∧
      Positioned .windows p s t (if w.address.family = .ipv4 then 252 else 203) r (some fd) := by
  have value := familyAt (os := .windows) (u := u) (s := s) e.geometry input h.broad
  have ptr := h.input
  let t1 := op48837d0006 u
  have pc0 : u.rip = plus p.entry 196 := h.here
  have ev0 : observe u ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 6), 5⟩ = ⟨plus p.entry 196,5,Operand.data .bind .windowsX86 p (.request 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,ptr,plus]
  have loc : t1.rip = plus p.entry 201 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 196 5 (.request 0 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 196 5 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 6), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op48837d0006_eq u h.live]
    exact .nil _
  generalize test : decide (w.address.family = .ipv4) = bad
  have cond : Cc.ne.eval t1.flags = bad := by
    rw [← test]
    change Cc.ne.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+0)) 6 u.flags) = _
    rw [ptr,value]
    cases w.address.family <;> rfl
  let jump := {t1 with rip := plus p.entry (if bad then 252 else 203)}
  have moved : op7531 t1 = jump := by
    unfold op7531
    rw [cond,loc]
    have valid : canonical (plus p.entry 252) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 252) (w := 1)
        (by change _ ≤ (image .bind .windowsX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 201+2+(49) = plus p.entry 252 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .windows p env) p.ret t1 [cpu .bind .windowsX86 p 201 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .ne 49, 2⟩ = ⟨plus p.entry 201,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 201 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 49, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7531_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry (if w.address.family = .ipv4 then 252 else 203) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩⟩

end Quic.ShellUDP.Bind.X86_64.BindProof
