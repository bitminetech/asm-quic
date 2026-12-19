import Proofs.QuicShellBindARM64Stage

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

theorem call_publish_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : RowReady .linux p s u w env fd 348) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxArm p 348 4 .none,cpu .bind .linuxArm p 352 4 .none,cpu .bind .linuxArm p 356 4 .none] t ∧
      DecoderEntry .linux p s w env (some w.sockets.length) t ∧
      Row p ((model .linux).reader s) ((model .linux).reader t) w fd ∧
      reg t 19 = p.arg ∧ reg t 21 = p.list := by
  have ok : fitsSlot (some w.sockets.length) := by
    intro i hi;cases hi;exact h.row.room
  have g := e.geometry
  let t1 := op910022e1 u
  have pc0 : u.pc = plus p.entry 348 := h.here
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 8 false) = ⟨plus p.entry 348,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op910183e0 t1
  have pc1 : t1.pc = plus p.entry 352 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 352,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 356 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 348 4 .none,cpu .bind .linuxArm p 352 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨87,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 8 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910022e1_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨88,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910183e0_eq _ t1]
    exact .nil _
  have atChild : t2.pc+(-532) = ShellAddress.Registered.linkedEntry .linuxArm+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x251e50#64+l.slide)+356+(-532) = 0x251da0#64+l.slide
    bv_omega
  have cont : t2.pc+4 = plus p.entry 360 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := op97ffff7b t2
  have atCall : t2.pc = plus p.entry 356 := loc
  have callEvent : observe t2 (.bl (-532)) = ⟨plus p.entry 356,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,atCall,Operand.data]
  have edge : Segment (engine .linux p env) p.ret t2 [cpu .bind .linuxArm p 356 4 .none] v := by
    refine congrStep (bodyStep (t := t2) e h.broad ⟨89,by decide⟩
      (.bl (-532)) (by rfl) atCall h.live (by intro h;cases h) ?_) callEvent
    rw [op97ffff7b_eq _ t2]
    exact .nil _
  have pointers : ShellAddress.ARM64.buffers v = decodeBuffers .linuxArm p (some w.sockets.length) := by
    change (⟨u.sp+96,reg u 23+8⟩ : ShellAddress.Buffers) = _
    rw [h.sp,h.slot]
    rfl
  exact ⟨v,run.append edge,⟨h.broad,h.stored,h.live,h.sp,atChild,cont,pointers,h.data,ok,
    h.x18,h.vec,h.tp⟩,h.row,h.ctx,h.output⟩

theorem call_copy_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : IndexReady .linux p s u w env fd 376) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxArm p 376 4 .none,cpu .bind .linuxArm p 380 4 .none,cpu .bind .linuxArm p 384 4 .none] t ∧
      DecoderEntry .linux p s w env none t ∧
      Committed p ((model .linux).reader s) ((model .linux).reader t) w env fd := by
  have ok : fitsSlot none := by
    intro i hi;cases hi
  have g := e.geometry
  let t1 := op910022a1 u
  have pc0 : u.pc = plus p.entry 376 := h.here
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 1) (.gpr 21) 8 false) = ⟨plus p.entry 376,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op910183e0 t1
  have pc1 : t1.pc = plus p.entry 380 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 380,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 384 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 376 4 .none,cpu .bind .linuxArm p 380 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨94,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 21) 8 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910022a1_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨95,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910183e0_eq _ t1]
    exact .nil _
  have atChild : t2.pc+(-560) = ShellAddress.Registered.linkedEntry .linuxArm+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x251e50#64+l.slide)+384+(-560) = 0x251da0#64+l.slide
    bv_omega
  have cont : t2.pc+4 = plus p.entry 388 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := op97ffff74 t2
  have atCall : t2.pc = plus p.entry 384 := loc
  have callEvent : observe t2 (.bl (-560)) = ⟨plus p.entry 384,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,atCall,Operand.data]
  have edge : Segment (engine .linux p env) p.ret t2 [cpu .bind .linuxArm p 384 4 .none] v := by
    refine congrStep (bodyStep (t := t2) e h.broad ⟨96,by decide⟩
      (.bl (-560)) (by rfl) atCall h.live (by intro h;cases h) ?_) callEvent
    rw [op97ffff74_eq _ t2]
    exact .nil _
  have pointers : ShellAddress.ARM64.buffers v = decodeBuffers .linuxArm p none := by
    change (⟨u.sp+96,reg u 21+8⟩ : ShellAddress.Buffers) = _
    rw [h.sp,h.output]
    rfl
  exact ⟨v,run.append edge,⟨h.broad,h.stored,h.live,h.sp,atChild,cont,pointers,h.data,ok,
    h.x18,h.vec,h.tp⟩,h.row⟩


theorem call_publish_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : RowReady .macos p s u w env fd 396) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 396 4 .none,cpu .bind .macosArm p 400 4 .none,cpu .bind .macosArm p 404 4 .none] t ∧
      DecoderEntry .macos p s w env (some w.sockets.length) t ∧
      Row p ((model .macos).reader s) ((model .macos).reader t) w fd ∧
      reg t 19 = p.arg ∧ reg t 21 = p.list := by
  have ok : fitsSlot (some w.sockets.length) := by
    intro i hi;cases hi;exact h.row.room
  have g := e.geometry
  let t1 := op910022e1 u
  have pc0 : u.pc = plus p.entry 396 := h.here
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 8 false) = ⟨plus p.entry 396,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op910183e0 t1
  have pc1 : t1.pc = plus p.entry 400 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 400,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 404 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 396 4 .none,cpu .bind .macosArm p 400 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨99,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 8 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910022e1_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨100,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910183e0_eq _ t1]
    exact .nil _
  have atChild : t2.pc+(-580) = ShellAddress.Registered.linkedEntry .macosArm+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x1000140f0#64+l.slide)+404+(-580) = 0x100014040#64+l.slide
    bv_omega
  have cont : t2.pc+4 = plus p.entry 408 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := op97ffff6f t2
  have atCall : t2.pc = plus p.entry 404 := loc
  have callEvent : observe t2 (.bl (-580)) = ⟨plus p.entry 404,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,atCall,Operand.data]
  have edge : Segment (engine .macos p env) p.ret t2 [cpu .bind .macosArm p 404 4 .none] v := by
    refine congrStep (bodyStep (t := t2) e h.broad ⟨101,by decide⟩
      (.bl (-580)) (by rfl) atCall h.live (by intro h;cases h) ?_) callEvent
    rw [op97ffff6f_eq _ t2]
    exact .nil _
  have pointers : ShellAddress.ARM64.buffers v = decodeBuffers .macosArm p (some w.sockets.length) := by
    change (⟨u.sp+96,reg u 23+8⟩ : ShellAddress.Buffers) = _
    rw [h.sp,h.slot]
    rfl
  exact ⟨v,run.append edge,⟨h.broad,h.stored,h.live,h.sp,atChild,cont,pointers,h.data,ok,
    h.x18,h.vec,h.tp⟩,h.row,h.ctx,h.output⟩

theorem call_copy_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : IndexReady .macos p s u w env fd 424) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 424 4 .none,cpu .bind .macosArm p 428 4 .none,cpu .bind .macosArm p 432 4 .none] t ∧
      DecoderEntry .macos p s w env none t ∧
      Committed p ((model .macos).reader s) ((model .macos).reader t) w env fd := by
  have ok : fitsSlot none := by
    intro i hi;cases hi
  have g := e.geometry
  let t1 := op910022a1 u
  have pc0 : u.pc = plus p.entry 424 := h.here
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 1) (.gpr 21) 8 false) = ⟨plus p.entry 424,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op910183e0 t1
  have pc1 : t1.pc = plus p.entry 428 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 428,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 432 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 424 4 .none,cpu .bind .macosArm p 428 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨106,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 21) 8 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910022a1_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨107,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910183e0_eq _ t1]
    exact .nil _
  have atChild : t2.pc+(-608) = ShellAddress.Registered.linkedEntry .macosArm+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x1000140f0#64+l.slide)+432+(-608) = 0x100014040#64+l.slide
    bv_omega
  have cont : t2.pc+4 = plus p.entry 436 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := op97ffff68 t2
  have atCall : t2.pc = plus p.entry 432 := loc
  have callEvent : observe t2 (.bl (-608)) = ⟨plus p.entry 432,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,atCall,Operand.data]
  have edge : Segment (engine .macos p env) p.ret t2 [cpu .bind .macosArm p 432 4 .none] v := by
    refine congrStep (bodyStep (t := t2) e h.broad ⟨108,by decide⟩
      (.bl (-608)) (by rfl) atCall h.live (by intro h;cases h) ?_) callEvent
    rw [op97ffff68_eq _ t2]
    exact .nil _
  have pointers : ShellAddress.ARM64.buffers v = decodeBuffers .macosArm p none := by
    change (⟨u.sp+96,reg u 21+8⟩ : ShellAddress.Buffers) = _
    rw [h.sp,h.output]
    rfl
  exact ⟨v,run.append edge,⟨h.broad,h.stored,h.live,h.sp,atChild,cont,pointers,h.data,ok,
    h.x18,h.vec,h.tp⟩,h.row⟩


theorem call_publish_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : RowReady .windows p s u w env fd 376) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 376 4 .none,cpu .bind .windowsArm p 380 4 .none,cpu .bind .windowsArm p 384 4 .none] t ∧
      DecoderEntry .windows p s w env (some w.sockets.length) t ∧
      Row p ((model .windows).reader s) ((model .windows).reader t) w fd ∧
      reg t 19 = p.arg ∧ reg t 21 = p.list := by
  have ok : fitsSlot (some w.sockets.length) := by
    intro i hi;cases hi;exact h.row.room
  have g := e.geometry
  let t1 := op910022e1 u
  have pc0 : u.pc = plus p.entry 376 := h.here
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 8 false) = ⟨plus p.entry 376,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op910183e0 t1
  have pc1 : t1.pc = plus p.entry 380 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 380,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 384 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 376 4 .none,cpu .bind .windowsArm p 380 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨94,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 8 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910022e1_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨95,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910183e0_eq _ t1]
    exact .nil _
  have atChild : t2.pc+(-672) = ShellAddress.Registered.linkedEntry .windowsArm+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001cde0#64+l.slide)+384+(-672) = 0x14001ccc0#64+l.slide
    bv_omega
  have cont : t2.pc+4 = plus p.entry 388 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := op97ffff58 t2
  have atCall : t2.pc = plus p.entry 384 := loc
  have callEvent : observe t2 (.bl (-672)) = ⟨plus p.entry 384,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,atCall,Operand.data]
  have edge : Segment (engine .windows p env) p.ret t2 [cpu .bind .windowsArm p 384 4 .none] v := by
    refine congrStep (bodyStep (t := t2) e h.broad ⟨96,by decide⟩
      (.bl (-672)) (by rfl) atCall h.live (by intro h;cases h) ?_) callEvent
    rw [op97ffff58_eq _ t2]
    exact .nil _
  have pointers : ShellAddress.ARM64.buffers v = decodeBuffers .windowsArm p (some w.sockets.length) := by
    change (⟨u.sp+96,reg u 23+8⟩ : ShellAddress.Buffers) = _
    rw [h.sp,h.slot]
    rfl
  exact ⟨v,run.append edge,⟨h.broad,h.stored,h.live,h.sp,atChild,cont,pointers,h.data,ok,
    h.x18,h.vec,h.tp⟩,h.row,h.ctx,h.output⟩

theorem call_copy_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : IndexReady .windows p s u w env fd 404) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 404 4 .none,cpu .bind .windowsArm p 408 4 .none,cpu .bind .windowsArm p 412 4 .none] t ∧
      DecoderEntry .windows p s w env none t ∧
      Committed p ((model .windows).reader s) ((model .windows).reader t) w env fd := by
  have ok : fitsSlot none := by
    intro i hi;cases hi
  have g := e.geometry
  let t1 := op910022a1 u
  have pc0 : u.pc = plus p.entry 404 := h.here
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 1) (.gpr 21) 8 false) = ⟨plus p.entry 404,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op910183e0 t1
  have pc1 : t1.pc = plus p.entry 408 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 408,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 412 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 404 4 .none,cpu .bind .windowsArm p 408 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨101,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 21) 8 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910022a1_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨102,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910183e0_eq _ t1]
    exact .nil _
  have atChild : t2.pc+(-700) = ShellAddress.Registered.linkedEntry .windowsArm+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001cde0#64+l.slide)+412+(-700) = 0x14001ccc0#64+l.slide
    bv_omega
  have cont : t2.pc+4 = plus p.entry 416 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := op97ffff51 t2
  have atCall : t2.pc = plus p.entry 412 := loc
  have callEvent : observe t2 (.bl (-700)) = ⟨plus p.entry 412,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,atCall,Operand.data]
  have edge : Segment (engine .windows p env) p.ret t2 [cpu .bind .windowsArm p 412 4 .none] v := by
    refine congrStep (bodyStep (t := t2) e h.broad ⟨103,by decide⟩
      (.bl (-700)) (by rfl) atCall h.live (by intro h;cases h) ?_) callEvent
    rw [op97ffff51_eq _ t2]
    exact .nil _
  have pointers : ShellAddress.ARM64.buffers v = decodeBuffers .windowsArm p none := by
    change (⟨u.sp+96,reg u 21+8⟩ : ShellAddress.Buffers) = _
    rw [h.sp,h.output]
    rfl
  exact ⟨v,run.append edge,⟨h.broad,h.stored,h.live,h.sp,atChild,cont,pointers,h.data,ok,
    h.x18,h.vec,h.tp⟩,h.row⟩


end Quic.ShellUDP.Bind.ARM64.BindProof
