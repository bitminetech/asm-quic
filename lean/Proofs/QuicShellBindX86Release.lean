import Proofs.QuicShellBindX86External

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

open Quic.ShellBind (Report failure)
variable {r : Report} {d : Option Word}

theorem closeArgs_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 393 r (some fd)) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxX86 p 393 3 .none,cpu .bind .linuxX86 p 396 5 .none] t ∧
      Positioned .linux p s t 401 r (some fd) ∧
      Arguments .linuxX86 p .kernel (args .linux t) t.mem.read (t.mem.readSize .d) (.provider (.close fd)) := by
  let t1 := op4c89ef u
  have pc0 : u.rip = plus p.entry 393 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ = ⟨plus p.entry 393,3,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opb803000000 t1
  have pc1 : t1.rip = plus p.entry 396 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rax) (.imm 3), 5⟩ = ⟨plus p.entry 396,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.rip = plus p.entry 401 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 393 3 .none,cpu .bind .linuxX86 p 396 5 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 393 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c89ef_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 396 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 3), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opb803000000_eq t1 h.live]
    exact .nil _
  refine ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  exact ⟨⟨rfl,rfl⟩,h.handle fd rfl⟩

theorem retire_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (grants : ShellBind.Allowed .linux w env)
    (h : Positioned .linux p s u 388 (started .linux) (some fd)) :
    let q := Query.provider (.close fd)
    Block (model .linux) p u env q (closePlan p q .linuxX86)
      (fun t => Positioned .linux p s t 408
        (failure .linux env (some fd)) (some fd)) := by
  intro q
  obtain ⟨v,store,hv⟩ := store_handle_linux (env := env) e h
  obtain ⟨a,run,pos,params⟩ := closeArgs_linux (env := env) e hv
  have plain : Plain q := .close _
  have call := kernel e grants pos (by decide) plain rfl rfl params
  refine Block.chain (zs := [cpu .bind .linuxX86 p 403 5 (.store 16 8)]) (store.append run) call rfl ?_
  intro t reply
  obtain ⟨x,save,hx⟩ := store_close_linux (env := env) e reply.toPositioned
  have returned : nativeInt .linux (t.regs.rax) env.release.close := reply.returned
  change t.regs.rax = env.release.close at returned
  rw [returned] at hx
  exact ⟨x,save,hx⟩


theorem closeArgs_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 478 r (some fd)) (fit : fd.toNat < 2^31) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 478 3 .none] t ∧
      Positioned .macos p s t 481 r (some fd) ∧
      preArgs .macos p t (.api 4) (.provider (.close fd)) := by
  let t1 := op4489ef u
  have pc0 : u.rip = plus p.entry 478 := h.here
  have ev0 : observe u ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩ = ⟨plus p.entry 478,3,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 481 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 478 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 478 3 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4489ef_eq u h.live]
    exact .nil _
  refine ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  intro m _
  refine ⟨rfl,?_⟩
  change Value.trunc .d u.regs.r13 = fd
  rw [h.handle fd rfl,truncD]
  exact narrowHandle fit

theorem retire_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (grants : ShellBind.Allowed .macos w env)
    (h : Positioned .macos p s u 473 (started .macos) (some fd)) (fit : fd.toNat < 2^31) :
    let q := Query.provider (.close fd)
    Block (model .macos) p u env q (closePlan p q .macosX86)
      (fun t => Positioned .macos p s t 491
        (failure .macos env (some fd)) (some fd)) := by
  intro q
  obtain ⟨v,store,hv⟩ := store_handle_macos (env := env) e h
  obtain ⟨a,run,pos,params⟩ := closeArgs_macos (env := env) e hv fit
  have plain : Plain q := .close _
  obtain ⟨b,stub,arrived⟩ := bridge_close_macos (env := env) (q := q) e pos rfl rfl params
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .macosX86 p 486 5 (.store 16 4)]) (store.append (run.append stub)) call rfl ?_
  intro t reply
  obtain ⟨x,save,hx⟩ := store_close_macos (env := env) e reply.toPositioned rfl
  have returned : nativeInt .macos (t.regs.rax) env.release.close := reply.returned
  have low := returned.low
  rw [low] at hx
  exact ⟨x,save,hx⟩


theorem closeArgs_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 468 r (some fd)) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 468 3 .none] t ∧
      Positioned .windows p s t 471 r (some fd) ∧
      preArgs .windows p t (.api 4) (.provider (.close fd)) := by
  let t1 := op4c89e9 u
  have pc0 : u.rip = plus p.entry 468 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ = ⟨plus p.entry 468,3,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 471 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 468 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 468 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c89e9_eq u h.live]
    exact .nil _
  refine ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  intro m _
  exact ⟨rfl,h.handle fd rfl⟩

theorem retire_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env)
    (h : Positioned .windows p s u 463 (started .windows) (some fd)) :
    let q := Query.provider (.close fd)
    Block (model .windows) p u env q (closePlan p q .windowsX86)
      (fun t => Positioned .windows p s t 481
        ({failure .windows env (some fd) with cleanup := 0}) (some fd)) := by
  intro q
  obtain ⟨v,store,hv⟩ := store_handle_windows (env := env) e h
  obtain ⟨a,run,pos,params⟩ := closeArgs_windows (env := env) e hv
  have plain : Plain q := .close _
  obtain ⟨b,stub,arrived⟩ := bridge_close_windows (env := env) (q := q) e pos rfl rfl params
  have call := Arrival.invoke e.geometry (w := w) grants plain arrived
  refine Block.chain (zs := [cpu .bind .windowsX86 p 476 5 (.store 16 4)]) (store.append (run.append stub)) call rfl ?_
  intro t reply
  obtain ⟨x,save,hx⟩ := store_close_windows (env := env) e reply.toPositioned rfl
  have returned : nativeInt .windows (t.regs.rax) env.release.close := reply.returned
  have low := returned.low
  rw [low] at hx
  exact ⟨x,save,hx⟩

theorem cleanup_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env)
    (h : Positioned .windows p s u 481 {failure .windows env d with cleanup := 0} d) :
    let q := Query.provider .cleanup
    Block (model .windows) p u env q (cleanupPlan p q .windowsX86)
      (fun t => Positioned .windows p s t 491 (failure .windows env d) d) := by
  intro q
  obtain ⟨b,stub,arrived⟩ := bridge_cleanup_windows (env := env) (q := q) e h rfl rfl
    (fun _ _ => ⟨rfl,rfl⟩)
  have call := Arrival.invoke e.geometry (w := w) grants .cleanup arrived
  refine Block.chain (zs := [cpu .bind .windowsX86 p 486 5 (.store 24 4)]) stub call rfl ?_
  intro t reply
  obtain ⟨x,save,hx⟩ := store_cleanup_windows (env := env) e reply.toPositioned rfl
  have low : (t.regs.rax).setWidth 32 = env.release.cleanup.setWidth 32 := reply.returned
  rw [low] at hx
  exact ⟨x,save,hx⟩

end Quic.ShellUDP.Bind.X86_64.BindProof
