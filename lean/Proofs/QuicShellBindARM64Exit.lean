import Proofs.QuicShellBindARM64Release

namespace Quic.ShellUDP.Bind.ARM64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

theorem conclude_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Stable .linux p s u) (loc : u.pc = plus p.entry 420)
    (code : (model .linux).status u = some (ShellBind.result .linux w env).status)
    (out : Published p ((model .linux).reader s) ((model .linux).reader u)
      (ShellBind.result .linux w env)) :
    Executes (engine .linux p env) p.ret u [] (finishPlan p .linuxArm) ((model .linux).Post p s w env) := by
  obtain ⟨t,run,back,abi,status,mem⟩ := finish_linux (env := env) e h loc
  have returned := (congrArg some status).trans code
  have same : (model .linux).reader t = (model .linux).reader u := by
    change readView t.mem = readView u.mem
    rw [mem]
  have frame : (model .linux).frame p s t := by
    intro x hx
    change t.mem.read8 x = _
    rw [mem]
    exact h.broad.outside x (fun hit => hx (hit.imp_left Or.inl))
  have post : (model .linux).Post p s w env t := by
    refine ⟨abi,frame,returned,?_⟩
    rw [same];exact out
  exact run.thenRun (ys := []) (.done (congrArg some back) post)

theorem failure_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Stable .linux p s u) (here : u.pc = plus p.entry 416)
    (code : (ShellBind.result .linux w env).status = 0)
    (out : Published p ((model .linux).reader s) ((model .linux).reader u)
      (ShellBind.result .linux w env)) :
    Executes (engine .linux p env) p.ret u [] (failurePlan p .linuxArm ++ finishPlan p .linuxArm)
      ((model .linux).Post p s w env) := by
  let t1 := opd2800000 u
  have pc0 : u.pc = plus p.entry 416 := here
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 416,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 420 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 416 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨104,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800000_eq _ u]
    exact .nil _
  have stable : Stable .linux p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  exact run.thenRun (conclude_linux e stable loc (by rw [code];rfl) out)

theorem success_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Stable .linux p s u) (here : u.pc = plus p.entry 388)
    (code : (ShellBind.result .linux w env).status = 0)
    (out : Published p ((model .linux).reader s) ((model .linux).reader u)
      (ShellBind.result .linux w env)) :
    Executes (engine .linux p env) p.ret u [] (successPlan p .linuxArm ++ finishPlan p .linuxArm)
      ((model .linux).Post p s w env) := by
  let t1 := opd2800000 u
  have pc0 : u.pc = plus p.entry 388 := here
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 388,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 392 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 388 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨97,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800000_eq _ u]
    exact .nil _
  let t2 := op14000007 t1
  have pc0b : t1.pc = plus p.entry 392 := loc
  have ev0b : observe t1 (.b 28) = ⟨plus p.entry 392,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0b,Operand.data]
  have edge : Segment (engine .linux p env) p.ret t1 [cpu .bind .linuxArm p 392 4 .none] t2 := by
    refine congrStep (bodyStep (t := t1) e h.broad ⟨98,by decide⟩
      (.b 28) (by rfl) pc0b h.live (by intro h;cases h) ?_) ev0b
    rw [op14000007_eq _ t1]
    exact .nil _
  have done : t2.pc = plus p.entry 420 := by
    change t1.pc+28 = _
    rw [loc];simp [plus,BitVec.add_assoc]
  have stable : Stable .linux p s t2 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  exact (run.append edge).thenRun (conclude_linux e stable done (by rw [code];rfl) out)


theorem conclude_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Stable .macos p s u) (loc : u.pc = plus p.entry 464)
    (code : (model .macos).status u = some (ShellBind.result .macos w env).status)
    (out : Published p ((model .macos).reader s) ((model .macos).reader u)
      (ShellBind.result .macos w env)) :
    Executes (engine .macos p env) p.ret u [] (finishPlan p .macosArm) ((model .macos).Post p s w env) := by
  obtain ⟨t,run,back,abi,status,mem⟩ := finish_macos (env := env) e h loc
  have returned := (congrArg some status).trans code
  have same : (model .macos).reader t = (model .macos).reader u := by
    change readView t.mem = readView u.mem
    rw [mem]
  have frame : (model .macos).frame p s t := by
    intro x hx
    change t.mem.read8 x = _
    rw [mem]
    exact h.broad.outside x (fun hit => hx (hit.imp_left Or.inl))
  have post : (model .macos).Post p s w env t := by
    refine ⟨abi,frame,returned,?_⟩
    rw [same];exact out
  exact run.thenRun (ys := []) (.done (congrArg some back) post)

theorem failure_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Stable .macos p s u) (here : u.pc = plus p.entry 460)
    (code : (ShellBind.result .macos w env).status = 0)
    (out : Published p ((model .macos).reader s) ((model .macos).reader u)
      (ShellBind.result .macos w env)) :
    Executes (engine .macos p env) p.ret u [] (failurePlan p .macosArm ++ finishPlan p .macosArm)
      ((model .macos).Post p s w env) := by
  let t1 := opd2800000 u
  have pc0 : u.pc = plus p.entry 460 := here
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 460,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 464 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 460 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨115,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800000_eq _ u]
    exact .nil _
  have stable : Stable .macos p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  exact run.thenRun (conclude_macos e stable loc (by rw [code];rfl) out)

theorem success_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Stable .macos p s u) (here : u.pc = plus p.entry 436)
    (code : (ShellBind.result .macos w env).status = 0)
    (out : Published p ((model .macos).reader s) ((model .macos).reader u)
      (ShellBind.result .macos w env)) :
    Executes (engine .macos p env) p.ret u [] (successPlan p .macosArm ++ finishPlan p .macosArm)
      ((model .macos).Post p s w env) := by
  let t1 := opd2800000 u
  have pc0 : u.pc = plus p.entry 436 := here
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 436,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 440 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 436 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨109,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800000_eq _ u]
    exact .nil _
  let t2 := op14000006 t1
  have pc0b : t1.pc = plus p.entry 440 := loc
  have ev0b : observe t1 (.b 24) = ⟨plus p.entry 440,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0b,Operand.data]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .bind .macosArm p 440 4 .none] t2 := by
    refine congrStep (bodyStep (t := t1) e h.broad ⟨110,by decide⟩
      (.b 24) (by rfl) pc0b h.live (by intro h;cases h) ?_) ev0b
    rw [op14000006_eq _ t1]
    exact .nil _
  have done : t2.pc = plus p.entry 464 := by
    change t1.pc+24 = _
    rw [loc];simp [plus,BitVec.add_assoc]
  have stable : Stable .macos p s t2 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  exact (run.append edge).thenRun (conclude_macos e stable done (by rw [code];rfl) out)


theorem conclude_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Stable .windows p s u) (loc : u.pc = plus p.entry 452)
    (code : (model .windows).status u = some (ShellBind.result .windows w env).status)
    (out : Published p ((model .windows).reader s) ((model .windows).reader u)
      (ShellBind.result .windows w env)) :
    Executes (engine .windows p env) p.ret u [] (finishPlan p .windowsArm) ((model .windows).Post p s w env) := by
  obtain ⟨t,run,back,abi,status,mem⟩ := finish_windows (env := env) e h loc
  have returned := (congrArg some status).trans code
  have same : (model .windows).reader t = (model .windows).reader u := by
    change readView t.mem = readView u.mem
    rw [mem]
  have frame : (model .windows).frame p s t := by
    intro x hx
    change t.mem.read8 x = _
    rw [mem]
    exact h.broad.outside x (fun hit => hx (hit.imp_left Or.inl))
  have post : (model .windows).Post p s w env t := by
    refine ⟨abi,frame,returned,?_⟩
    rw [same];exact out
  exact run.thenRun (ys := []) (.done (congrArg some back) post)

theorem failure_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Stable .windows p s u) (here : u.pc = plus p.entry 448)
    (code : (ShellBind.result .windows w env).status = 0)
    (out : Published p ((model .windows).reader s) ((model .windows).reader u)
      (ShellBind.result .windows w env)) :
    Executes (engine .windows p env) p.ret u [] (failurePlan p .windowsArm ++ finishPlan p .windowsArm)
      ((model .windows).Post p s w env) := by
  let t1 := opd2800000 u
  have pc0 : u.pc = plus p.entry 448 := here
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 448,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 452 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 448 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨112,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800000_eq _ u]
    exact .nil _
  have stable : Stable .windows p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  exact run.thenRun (conclude_windows e stable loc (by rw [code];rfl) out)

theorem success_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Stable .windows p s u) (here : u.pc = plus p.entry 416)
    (code : (ShellBind.result .windows w env).status = 0)
    (out : Published p ((model .windows).reader s) ((model .windows).reader u)
      (ShellBind.result .windows w env)) :
    Executes (engine .windows p env) p.ret u [] (successPlan p .windowsArm ++ finishPlan p .windowsArm)
      ((model .windows).Post p s w env) := by
  let t1 := opd2800000 u
  have pc0 : u.pc = plus p.entry 416 := here
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 416,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 420 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 416 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨104,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800000_eq _ u]
    exact .nil _
  let t2 := op14000008 t1
  have pc0b : t1.pc = plus p.entry 420 := loc
  have ev0b : observe t1 (.b 32) = ⟨plus p.entry 420,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0b,Operand.data]
  have edge : Segment (engine .windows p env) p.ret t1 [cpu .bind .windowsArm p 420 4 .none] t2 := by
    refine congrStep (bodyStep (t := t1) e h.broad ⟨105,by decide⟩
      (.b 32) (by rfl) pc0b h.live (by intro h;cases h) ?_) ev0b
    rw [op14000008_eq _ t1]
    exact .nil _
  have done : t2.pc = plus p.entry 452 := by
    change t1.pc+32 = _
    rw [loc];simp [plus,BitVec.add_assoc]
  have stable : Stable .windows p s t2 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  exact (run.append edge).thenRun (conclude_windows e stable done (by rw [code];rfl) out)


end Quic.ShellUDP.Bind.ARM64.BindProof
