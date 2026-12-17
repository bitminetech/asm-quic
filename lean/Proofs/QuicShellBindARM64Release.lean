import Proofs.QuicShellBindARM64External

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

open Quic.ShellBind (Report failure)
variable {r : Report} {d : Option Word}

theorem closeArgs_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 400 r (some fd)) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxArm p 400 4 .none,cpu .bind .linuxArm p 404 4 .none] t ∧
      Positioned .linux p s t 408 r (some fd) ∧
      Arguments .linuxArm p .kernel (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (.close fd)) := by
  let t1 := opaa1603e0 u
  have pc0 : u.pc = plus p.entry 400 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 400,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opd2800728 t1
  have pc1 : t1.pc = plus p.entry 404 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 8) 57 0) = ⟨plus p.entry 404,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 408 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 400 4 .none,cpu .bind .linuxArm p 404 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨100,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1603e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨101,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 8) 57 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd2800728_eq _ t1]
    exact .nil _
  refine ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  exact ⟨⟨rfl,rfl⟩,h.handle fd rfl⟩

theorem retire_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (grants : ShellBind.Allowed .linux w env)
    (h : Positioned .linux p s u 396 (started .linux) (some fd)) :
    let q := Query.provider (.close fd)
    Block (model .linux) p u env q (closePlan p q .linuxArm)
      (fun t => Positioned .linux p s t 416
        (failure .linux env (some fd)) (some fd)) := by
  intro q
  obtain ⟨v,store,hv⟩ := store_handle_linux (env := env) e h
  obtain ⟨a,run,pos,params⟩ := closeArgs_linux (env := env) e hv
  have plain : Plain q := .close _
  have call := kernel e grants pos (by decide) plain rfl rfl params
  refine Block.chain (zs := [cpu .bind .linuxArm p 412 4 (.store 16 8)]) (store.append run) call rfl ?_
  intro t reply
  obtain ⟨x,save,hx⟩ := store_close_linux (env := env) e reply.toPositioned
  have returned : nativeInt .linux (reg t 0) env.release.close := reply.returned
  change reg t 0 = env.release.close at returned
  rw [returned] at hx
  exact ⟨x,save,hx⟩


theorem closeArgs_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 448 r (some fd)) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 448 4 .none] t ∧
      Positioned .macos p s t 452 r (some fd) ∧
      Arguments .macosArm p (.api 4) (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (.close fd)) := by
  let t1 := opaa1603e0 u
  have pc0 : u.pc = plus p.entry 448 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 448,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 452 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 448 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨112,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1603e0_eq _ u]
    exact .nil _
  refine ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  exact ⟨rfl,h.handle fd rfl⟩

theorem retire_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (grants : ShellBind.Allowed .macos w env)
    (h : Positioned .macos p s u 444 (started .macos) (some fd)) :
    let q := Query.provider (.close fd)
    Block (model .macos) p u env q (closePlan p q .macosArm)
      (fun t => Positioned .macos p s t 460
        (failure .macos env (some fd)) (some fd)) := by
  intro q
  obtain ⟨v,store,hv⟩ := store_handle_macos (env := env) e h
  obtain ⟨a,run,pos,params⟩ := closeArgs_macos (env := env) e hv
  have plain : Plain q := .close _
  obtain ⟨b,stub,arrived⟩ := bridge_close_macos (env := env) (q := q) e pos rfl rfl params
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .macosArm p 456 4 (.store 16 4)]) (store.append (run.append stub)) call rfl ?_
  intro t reply
  obtain ⟨x,save,hx⟩ := store_close_macos (env := env) e reply.toPositioned rfl
  have returned : nativeInt .macos (reg t 0) env.release.close := reply.returned
  have low := returned.low
  rw [low] at hx
  exact ⟨x,save,hx⟩


theorem closeArgs_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 428 r (some fd)) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 428 4 .none] t ∧
      Positioned .windows p s t 432 r (some fd) ∧
      Arguments .windowsArm p (.api 4) (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (.close fd)) := by
  let t1 := opaa1603e0 u
  have pc0 : u.pc = plus p.entry 428 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 428,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 432 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 428 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨107,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1603e0_eq _ u]
    exact .nil _
  refine ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  exact ⟨rfl,h.handle fd rfl⟩

theorem retire_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env)
    (h : Positioned .windows p s u 424 (started .windows) (some fd)) :
    let q := Query.provider (.close fd)
    Block (model .windows) p u env q (closePlan p q .windowsArm)
      (fun t => Positioned .windows p s t 440
        ({failure .windows env (some fd) with cleanup := 0}) (some fd)) := by
  intro q
  obtain ⟨v,store,hv⟩ := store_handle_windows (env := env) e h
  obtain ⟨a,run,pos,params⟩ := closeArgs_windows (env := env) e hv
  have plain : Plain q := .close _
  obtain ⟨b,stub,arrived⟩ := bridge_close_windows (env := env) (q := q) e pos rfl rfl params
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .windowsArm p 436 4 (.store 16 4)]) (store.append (run.append stub)) call rfl ?_
  intro t reply
  obtain ⟨x,save,hx⟩ := store_close_windows (env := env) e reply.toPositioned rfl
  have returned : nativeInt .windows (reg t 0) env.release.close := reply.returned
  have low := returned.low
  rw [low] at hx
  exact ⟨x,save,hx⟩

theorem cleanup_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env)
    (h : Positioned .windows p s u 440 {failure .windows env d with cleanup := 0} d) :
    let q := Query.provider .cleanup
    Block (model .windows) p u env q (cleanupPlan p q .windowsArm)
      (fun t => Positioned .windows p s t 448 (failure .windows env d) d) := by
  intro q
  obtain ⟨b,stub,arrived⟩ := bridge_cleanup_windows (env := env) (q := q) e h rfl rfl
    ⟨rfl,rfl⟩
  have call := Arrival.invoke e.geometry (w := w) grants .cleanup arrived
  refine Block.chain (zs := [cpu .bind .windowsArm p 444 4 (.store 24 4)]) stub call rfl ?_
  intro t reply
  obtain ⟨x,save,hx⟩ := store_cleanup_windows (env := env) e reply.toPositioned rfl
  have low : (reg t 0).setWidth 32 = env.release.cleanup.setWidth 32 := reply.returned
  rw [low] at hx
  exact ⟨x,save,hx⟩

end Quic.ShellUDP.Bind.ARM64.BindProof
