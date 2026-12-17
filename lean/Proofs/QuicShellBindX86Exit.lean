import Proofs.QuicShellBindX86Release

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

theorem conclude_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Stable .linux p s u) (loc : u.rip = plus p.entry 413)
    (code : (model .linux).status u = some (ShellBind.result .linux w env).status)
    (out : Published p ((model .linux).reader s) ((model .linux).reader u)
      (ShellBind.result .linux w env)) :
    Executes (engine .linux p env) p.ret u [] (finishPlan p .linuxX86) ((model .linux).Post p s w env) := by
  obtain ⟨t,run,back,abi,status,mem⟩ := finish_linux (env := env) e h loc
  have returned := (congrArg some status).trans code
  have same : (model .linux).reader t = (model .linux).reader u := by
    change readView t.mem = readView u.mem
    rw [mem]
  have frame : (model .linux).frame p s t := by
    intro x hx
    change t.mem.read x = _
    rw [mem]
    exact h.broad x (fun hit => hx (hit.imp_left Or.inl))
  have post : (model .linux).Post p s w env t := by
    refine ⟨abi,frame,returned,?_⟩
    rw [same];exact out
  exact run.thenRun (ys := []) (.done (congrArg some back) post)

theorem failure_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Stable .linux p s u) (here : u.rip = plus p.entry 408)
    (code : (ShellBind.result .linux w env).status = 0)
    (out : Published p ((model .linux).reader s) ((model .linux).reader u)
      (ShellBind.result .linux w env)) :
    Executes (engine .linux p env) p.ret u [] (failurePlan p .linuxX86 ++ finishPlan p .linuxX86)
      ((model .linux).Post p s w env) := by
  let t1 := opb800000000 u
  have pc0 : u.rip = plus p.entry 408 := here
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ = ⟨plus p.entry 408,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 413 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 408 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 408 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb800000000_eq u h.live]
    exact .nil _
  have stable : Stable .linux p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  exact run.thenRun (conclude_linux e stable loc (by rw [code];rfl) out)

theorem success_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Stable .linux p s u) (here : u.rip = plus p.entry 381)
    (code : (ShellBind.result .linux w env).status = 0)
    (out : Published p ((model .linux).reader s) ((model .linux).reader u)
      (ShellBind.result .linux w env)) :
    Executes (engine .linux p env) p.ret u [] (successPlan p .linuxX86 ++ finishPlan p .linuxX86)
      ((model .linux).Post p s w env) := by
  let t1 := opb800000000 u
  have pc0 : u.rip = plus p.entry 381 := here
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ = ⟨plus p.entry 381,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 386 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 381 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 381 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb800000000_eq u h.live]
    exact .nil _
  have g := e.geometry
  have valid : canonical (plus p.entry 413) = true := by
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 413) (w := 1)
      (by change _ ≤ (image .bind .linuxX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have jump : t1.rip+2+25 = plus p.entry 413 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  have checked : canonical (t1.rip+2+25) = true := by rw [jump];exact valid
  let t2 := opeb19 t1
  have pc0b : t1.rip = plus p.entry 386 := loc
  have ev0b : observe t1 ⟨.jmp (.rel 25), 2⟩ = ⟨plus p.entry 386,2,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0b,Operand.data]
  have edge : Segment (engine .linux p env) p.ret t1 [cpu .bind .linuxX86 p 386 2 .none] t2 := by
    refine congrStep (bodyStep (t := t1) e h.broad 386 2 (by decide) (by decide) (by decide)
      ⟨.jmp (.rel 25), 2⟩ (by rfl) pc0b h.live ?_) ev0b
    rw [opeb19_eq t1 h.live checked]
    exact .nil _
  have done : t2.rip = plus p.entry 413 := by
    exact jump
  have stable : Stable .linux p s t2 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  exact (run.append edge).thenRun (conclude_linux e stable done (by rw [code];rfl) out)


theorem conclude_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Stable .macos p s u) (loc : u.rip = plus p.entry 496)
    (code : (model .macos).status u = some (ShellBind.result .macos w env).status)
    (out : Published p ((model .macos).reader s) ((model .macos).reader u)
      (ShellBind.result .macos w env)) :
    Executes (engine .macos p env) p.ret u [] (finishPlan p .macosX86) ((model .macos).Post p s w env) := by
  obtain ⟨t,run,back,abi,status,mem⟩ := finish_macos (env := env) e h loc
  have returned := (congrArg some status).trans code
  have same : (model .macos).reader t = (model .macos).reader u := by
    change readView t.mem = readView u.mem
    rw [mem]
  have frame : (model .macos).frame p s t := by
    intro x hx
    change t.mem.read x = _
    rw [mem]
    exact h.broad x (fun hit => hx (hit.imp_left Or.inl))
  have post : (model .macos).Post p s w env t := by
    refine ⟨abi,frame,returned,?_⟩
    rw [same];exact out
  exact run.thenRun (ys := []) (.done (congrArg some back) post)

theorem failure_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Stable .macos p s u) (here : u.rip = plus p.entry 491)
    (code : (ShellBind.result .macos w env).status = 0)
    (out : Published p ((model .macos).reader s) ((model .macos).reader u)
      (ShellBind.result .macos w env)) :
    Executes (engine .macos p env) p.ret u [] (failurePlan p .macosX86 ++ finishPlan p .macosX86)
      ((model .macos).Post p s w env) := by
  let t1 := opb800000000 u
  have pc0 : u.rip = plus p.entry 491 := here
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ = ⟨plus p.entry 491,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 496 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 491 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 491 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb800000000_eq u h.live]
    exact .nil _
  have stable : Stable .macos p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  exact run.thenRun (conclude_macos e stable loc (by rw [code];rfl) out)

theorem success_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Stable .macos p s u) (here : u.rip = plus p.entry 466)
    (code : (ShellBind.result .macos w env).status = 0)
    (out : Published p ((model .macos).reader s) ((model .macos).reader u)
      (ShellBind.result .macos w env)) :
    Executes (engine .macos p env) p.ret u [] (successPlan p .macosX86 ++ finishPlan p .macosX86)
      ((model .macos).Post p s w env) := by
  let t1 := opb800000000 u
  have pc0 : u.rip = plus p.entry 466 := here
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ = ⟨plus p.entry 466,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 471 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 466 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 466 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb800000000_eq u h.live]
    exact .nil _
  have g := e.geometry
  have valid : canonical (plus p.entry 496) = true := by
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 496) (w := 1)
      (by change _ ≤ (image .bind .macosX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have jump : t1.rip+2+23 = plus p.entry 496 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  have checked : canonical (t1.rip+2+23) = true := by rw [jump];exact valid
  let t2 := opeb17 t1
  have pc0b : t1.rip = plus p.entry 471 := loc
  have ev0b : observe t1 ⟨.jmp (.rel 23), 2⟩ = ⟨plus p.entry 471,2,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0b,Operand.data]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .bind .macosX86 p 471 2 .none] t2 := by
    refine congrStep (bodyStep (t := t1) e h.broad 471 2 (by decide) (by decide) (by decide)
      ⟨.jmp (.rel 23), 2⟩ (by rfl) pc0b h.live ?_) ev0b
    rw [opeb17_eq t1 h.live checked]
    exact .nil _
  have done : t2.rip = plus p.entry 496 := by
    exact jump
  have stable : Stable .macos p s t2 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  exact (run.append edge).thenRun (conclude_macos e stable done (by rw [code];rfl) out)


theorem conclude_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Stable .windows p s u) (loc : u.rip = plus p.entry 496)
    (code : (model .windows).status u = some (ShellBind.result .windows w env).status)
    (out : Published p ((model .windows).reader s) ((model .windows).reader u)
      (ShellBind.result .windows w env)) :
    Executes (engine .windows p env) p.ret u [] (finishPlan p .windowsX86) ((model .windows).Post p s w env) := by
  obtain ⟨t,run,back,abi,status,mem⟩ := finish_windows (env := env) e h loc
  have returned := (congrArg some status).trans code
  have same : (model .windows).reader t = (model .windows).reader u := by
    change readView t.mem = readView u.mem
    rw [mem]
  have frame : (model .windows).frame p s t := by
    intro x hx
    change t.mem.read x = _
    rw [mem]
    exact h.broad x (fun hit => hx (hit.imp_left Or.inl))
  have post : (model .windows).Post p s w env t := by
    refine ⟨abi,frame,returned,?_⟩
    rw [same];exact out
  exact run.thenRun (ys := []) (.done (congrArg some back) post)

theorem failure_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Stable .windows p s u) (here : u.rip = plus p.entry 491)
    (code : (ShellBind.result .windows w env).status = 0)
    (out : Published p ((model .windows).reader s) ((model .windows).reader u)
      (ShellBind.result .windows w env)) :
    Executes (engine .windows p env) p.ret u [] (failurePlan p .windowsX86 ++ finishPlan p .windowsX86)
      ((model .windows).Post p s w env) := by
  let t1 := opb800000000 u
  have pc0 : u.rip = plus p.entry 491 := here
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ = ⟨plus p.entry 491,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 496 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 491 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 491 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb800000000_eq u h.live]
    exact .nil _
  have stable : Stable .windows p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  exact run.thenRun (conclude_windows e stable loc (by rw [code];rfl) out)

theorem success_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Stable .windows p s u) (here : u.rip = plus p.entry 456)
    (code : (ShellBind.result .windows w env).status = 0)
    (out : Published p ((model .windows).reader s) ((model .windows).reader u)
      (ShellBind.result .windows w env)) :
    Executes (engine .windows p env) p.ret u [] (successPlan p .windowsX86 ++ finishPlan p .windowsX86)
      ((model .windows).Post p s w env) := by
  let t1 := opb800000000 u
  have pc0 : u.rip = plus p.entry 456 := here
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ = ⟨plus p.entry 456,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 461 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 456 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 456 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb800000000_eq u h.live]
    exact .nil _
  have g := e.geometry
  have valid : canonical (plus p.entry 496) = true := by
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 496) (w := 1)
      (by change _ ≤ (image .bind .windowsX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have jump : t1.rip+2+33 = plus p.entry 496 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  have checked : canonical (t1.rip+2+33) = true := by rw [jump];exact valid
  let t2 := opeb21 t1
  have pc0b : t1.rip = plus p.entry 461 := loc
  have ev0b : observe t1 ⟨.jmp (.rel 33), 2⟩ = ⟨plus p.entry 461,2,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0b,Operand.data]
  have edge : Segment (engine .windows p env) p.ret t1 [cpu .bind .windowsX86 p 461 2 .none] t2 := by
    refine congrStep (bodyStep (t := t1) e h.broad 461 2 (by decide) (by decide) (by decide)
      ⟨.jmp (.rel 33), 2⟩ (by rfl) pc0b h.live ?_) ev0b
    rw [opeb21_eq t1 h.live checked]
    exact .nil _
  have done : t2.rip = plus p.entry 496 := by
    exact jump
  have stable : Stable .windows p s t2 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  exact (run.append edge).thenRun (conclude_windows e stable done (by rw [code];rfl) out)


end Quic.ShellUDP.Bind.X86_64.BindProof
