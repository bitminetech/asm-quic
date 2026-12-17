import Proofs.QuicShellBindARM64Bridge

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

open Quic.ShellBind (Report)
variable {r : Report} {d : Option Word} {q : Query}


theorem bridge_socket_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 108 r d) (dest : (transfer .macosArm q).dest = (.api 0))
    (link : (transfer .macosArm q).resume = 112)
    (params : Arguments .macosArm p (.api 0) (args u) u.mem.read8 (u.mem.readSized .W32 false) q) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 108 4 .none,bridge p ⟨0x10001c5e0,[0x70,0x00,0x00,0x90,0x10,0x52,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x1000280a0⟩ 0 4 false,bridge p ⟨0x10001c5e0,[0x70,0x00,0x00,0x90,0x10,0x52,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x1000280a0⟩ 4 4 true,bridge p ⟨0x10001c5e0,[0x70,0x00,0x00,0x90,0x10,0x52,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x1000280a0⟩ 8 4 false] t ∧ Arrival .macos p s t r d env 0 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x10001c5e0,[0x70,0x00,0x00,0x90,0x10,0x52,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x1000280a0⟩
  have mem : b ∈ (image .bind (profile .macos)).imports := .head _
  have destEq : plus p.entry 108+33924 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x1000140f0#64+l.slide)+108+33924 = 0x10001c5e0#64+l.slide
    bv_omega
  let t1 := op94002121 u
  have pc0 : u.pc = plus p.entry 108 := atPC
  have ev0 : observe u (.bl 33924) = ⟨plus p.entry 108,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+33924 = _
    rw [pc0];exact destEq
  have resumeAt : reg t1 30 = plus p.entry 112 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+49152+160 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 16384 = 0 := l.pageSlide
    have low : (0x10001c000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (4295081984+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x10001c5e0#64+l.slide) &&& _) + _ + _ = 0x1000280a0#64+l.slide
    rw [show 0x10001c5e0#64+l.slide = (0x10001c000#64+l.slide)+1504 by bv_omega,
      page _ _ (by decide) low]
    bv_omega
  let t2 := op90000070 t1
  have slotAddr : reg t2 16 + 160 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+49152+160 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 160) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 0 (by decide)).1
  let t3 := opf9405210 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 0 := by
    change u.mem.read64 (reg t2 16 + 160) = _
    rw [slotAddr];exact Loaded.slotValue e (t := u) broad 0 (by decide)
  have loc0 : t1.pc = plus (b.thunk+p.slide) 0 := by
    change t1.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t1 (.adr true (.gpr 16) 49152) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t2.pc = plus (b.thunk+p.slide) 4 := by
    change t1.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 160)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t4) g (j := 0) (by decide) h.live api
  have resumeEq : plus p.entry 112 = resume .macosArm p q := by rw [resume,link]
  have ready : Ready .macos p t4 (.api 0) q := by
    refine ⟨dest,h.live,h.sp,alignedFrame (os := .macos) g,resumeAt.trans resumeEq,?_,?_,params⟩
    · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
    · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)
  have parked : Parked .macos p s t4 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.sp,
      resumeAt.trans resumeEq,h.x18,h.vec,h.tp⟩
  refine ⟨t4,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad ⟨27,by decide⟩
    (.bl 33924) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op94002121_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 49152) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [op90000070_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 160)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9405210_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _

theorem bridge_send_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 308 r d) (dest : (transfer .macosArm q).dest = (.api 1))
    (link : (transfer .macosArm q).resume = 312)
    (params : Arguments .macosArm p (.api 1) (args u) u.mem.read8 (u.mem.readSized .W32 false) q) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 308 4 .none,bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 0 4 false,bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 4 4 true,bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 8 4 false] t ∧ Arrival .macos p s t r d env 1 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩
  have mem : b ∈ (image .bind (profile .macos)).imports := .tail _ (.head _)
  have destEq : plus p.entry 308+33712 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x1000140f0#64+l.slide)+308+33712 = 0x10001c5d4#64+l.slide
    bv_omega
  let t1 := op940020ec u
  have pc0 : u.pc = plus p.entry 308 := atPC
  have ev0 : observe u (.bl 33712) = ⟨plus p.entry 308,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+33712 = _
    rw [pc0];exact destEq
  have resumeAt : reg t1 30 = plus p.entry 312 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+49152+152 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 16384 = 0 := l.pageSlide
    have low : (0x10001c000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (4295081984+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x10001c5d4#64+l.slide) &&& _) + _ + _ = 0x100028098#64+l.slide
    rw [show 0x10001c5d4#64+l.slide = (0x10001c000#64+l.slide)+1492 by bv_omega,
      page _ _ (by decide) low]
    bv_omega
  let t2 := op90000070 t1
  have slotAddr : reg t2 16 + 152 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+49152+152 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 152) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 1 (by decide)).1
  let t3 := opf9404e10 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 1 := by
    change u.mem.read64 (reg t2 16 + 152) = _
    rw [slotAddr];exact Loaded.slotValue e (t := u) broad 1 (by decide)
  have loc0 : t1.pc = plus (b.thunk+p.slide) 0 := by
    change t1.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t1 (.adr true (.gpr 16) 49152) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t2.pc = plus (b.thunk+p.slide) 4 := by
    change t1.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 152)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t4) g (j := 1) (by decide) h.live api
  have resumeEq : plus p.entry 312 = resume .macosArm p q := by rw [resume,link]
  have ready : Ready .macos p t4 (.api 1) q := by
    refine ⟨dest,h.live,h.sp,alignedFrame (os := .macos) g,resumeAt.trans resumeEq,?_,?_,params⟩
    · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
    · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)
  have parked : Parked .macos p s t4 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.sp,
      resumeAt.trans resumeEq,h.x18,h.vec,h.tp⟩
  refine ⟨t4,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad ⟨77,by decide⟩
    (.bl 33712) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op940020ec_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 49152) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [op90000070_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 152)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9404e10_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _

theorem bridge_close_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 452 r d) (dest : (transfer .macosArm q).dest = (.api 4))
    (link : (transfer .macosArm q).resume = 456)
    (params : Arguments .macosArm p (.api 4) (args u) u.mem.read8 (u.mem.readSized .W32 false) q) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 452 4 .none,bridge p ⟨0x10001c574,[0x70,0x00,0x00,0x90,0x10,0x2e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028058⟩ 0 4 false,bridge p ⟨0x10001c574,[0x70,0x00,0x00,0x90,0x10,0x2e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028058⟩ 4 4 true,bridge p ⟨0x10001c574,[0x70,0x00,0x00,0x90,0x10,0x2e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028058⟩ 8 4 false] t ∧ Arrival .macos p s t r d env 4 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x10001c574,[0x70,0x00,0x00,0x90,0x10,0x2e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028058⟩
  have mem : b ∈ (image .bind (profile .macos)).imports := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have destEq : plus p.entry 452+33472 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x1000140f0#64+l.slide)+452+33472 = 0x10001c574#64+l.slide
    bv_omega
  let t1 := op940020b0 u
  have pc0 : u.pc = plus p.entry 452 := atPC
  have ev0 : observe u (.bl 33472) = ⟨plus p.entry 452,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+33472 = _
    rw [pc0];exact destEq
  have resumeAt : reg t1 30 = plus p.entry 456 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+49152+88 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 16384 = 0 := l.pageSlide
    have low : (0x10001c000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (4295081984+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x10001c574#64+l.slide) &&& _) + _ + _ = 0x100028058#64+l.slide
    rw [show 0x10001c574#64+l.slide = (0x10001c000#64+l.slide)+1396 by bv_omega,
      page _ _ (by decide) low]
    bv_omega
  let t2 := op90000070 t1
  have slotAddr : reg t2 16 + 88 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+49152+88 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 88) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 4 (by decide)).1
  let t3 := opf9402e10 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 4 := by
    change u.mem.read64 (reg t2 16 + 88) = _
    rw [slotAddr];exact Loaded.slotValue e (t := u) broad 4 (by decide)
  have loc0 : t1.pc = plus (b.thunk+p.slide) 0 := by
    change t1.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t1 (.adr true (.gpr 16) 49152) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t2.pc = plus (b.thunk+p.slide) 4 := by
    change t1.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 88)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t4) g (j := 4) (by decide) h.live api
  have resumeEq : plus p.entry 456 = resume .macosArm p q := by rw [resume,link]
  have ready : Ready .macos p t4 (.api 4) q := by
    refine ⟨dest,h.live,h.sp,alignedFrame (os := .macos) g,resumeAt.trans resumeEq,?_,?_,params⟩
    · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
    · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)
  have parked : Parked .macos p s t4 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.sp,
      resumeAt.trans resumeEq,h.x18,h.vec,h.tp⟩
  refine ⟨t4,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad ⟨113,by decide⟩
    (.bl 33472) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op940020b0_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 49152) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [op90000070_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 88)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9402e10_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _

theorem bridge_socket_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 124 r d) (dest : (transfer .windowsArm q).dest = (.api 0))
    (link : (transfer .windowsArm q).resume = 128)
    (params : Arguments .windowsArm p (.api 0) (args u) u.mem.read8 (u.mem.readSized .W32 false) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 124 4 .none,bridge p ⟨0x14001dce0,[0x10,0x00,0x00,0xb0,0x10,0x26,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec48⟩ 0 4 false,bridge p ⟨0x14001dce0,[0x10,0x00,0x00,0xb0,0x10,0x26,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec48⟩ 4 4 true,bridge p ⟨0x14001dce0,[0x10,0x00,0x00,0xb0,0x10,0x26,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec48⟩ 8 4 false] t ∧ Arrival .windows p s t r d env 0 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x14001dce0,[0x10,0x00,0x00,0xb0,0x10,0x26,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec48⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .head _
  have destEq : plus p.entry 124+3716 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001cde0#64+l.slide)+124+3716 = 0x14001dce0#64+l.slide
    bv_omega
  let t1 := op940003a1 u
  have pc0 : u.pc = plus p.entry 124 := atPC
  have ev0 : observe u (.bl 3716) = ⟨plus p.entry 124,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+3716 = _
    rw [pc0];exact destEq
  have resumeAt : reg t1 30 = plus p.entry 128 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+4096+3144 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 4096 = 0 := l.pageSlide
    have low : (0x14001d000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (5368827904+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x14001dce0#64+l.slide) &&& _) + _ + _ = 0x14001ec48#64+l.slide
    rw [show 0x14001dce0#64+l.slide = (0x14001d000#64+l.slide)+3296 by bv_omega,
      page _ _ (by decide) low]
    bv_omega
  let t2 := opb0000010 t1
  have slotAddr : reg t2 16 + 3144 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+4096+3144 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 3144) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 0 (by decide)).1
  let t3 := opf9462610 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 0 := by
    change u.mem.read64 (reg t2 16 + 3144) = _
    rw [slotAddr];exact Loaded.slotValue e (t := u) broad 0 (by decide)
  have loc0 : t1.pc = plus (b.thunk+p.slide) 0 := by
    change t1.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t1 (.adr true (.gpr 16) 4096) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t2.pc = plus (b.thunk+p.slide) 4 := by
    change t1.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3144)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t4) g (j := 0) (by decide) h.live api
  have resumeEq : plus p.entry 128 = resume .windowsArm p q := by rw [resume,link]
  have ready : Ready .windows p t4 (.api 0) q := by
    refine ⟨dest,h.live,h.sp,alignedFrame (os := .windows) g,resumeAt.trans resumeEq,?_,?_,params⟩
    · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
    · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)
  have parked : Parked .windows p s t4 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.sp,
      resumeAt.trans resumeEq,h.x18,h.vec,h.tp⟩
  refine ⟨t4,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad ⟨31,by decide⟩
    (.bl 3716) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op940003a1_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 4096) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [opb0000010_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3144)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9462610_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _

theorem bridge_recv_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 264 r d) (dest : (transfer .windowsArm q).dest = (.api 1))
    (link : (transfer .windowsArm q).resume = 268)
    (params : Arguments .windowsArm p (.api 1) (args u) u.mem.read8 (u.mem.readSized .W32 false) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 264 4 .none,bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 0 4 false,bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 4 4 true,bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 8 4 false] t ∧ Arrival .windows p s t r d env 1 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .tail _ (.head _)
  have destEq : plus p.entry 264+3600 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001cde0#64+l.slide)+264+3600 = 0x14001dcf8#64+l.slide
    bv_omega
  let t1 := op94000384 u
  have pc0 : u.pc = plus p.entry 264 := atPC
  have ev0 : observe u (.bl 3600) = ⟨plus p.entry 264,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+3600 = _
    rw [pc0];exact destEq
  have resumeAt : reg t1 30 = plus p.entry 268 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+4096+3136 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 4096 = 0 := l.pageSlide
    have low : (0x14001d000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (5368827904+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x14001dcf8#64+l.slide) &&& _) + _ + _ = 0x14001ec40#64+l.slide
    rw [show 0x14001dcf8#64+l.slide = (0x14001d000#64+l.slide)+3320 by bv_omega,
      page _ _ (by decide) low]
    bv_omega
  let t2 := opb0000010 t1
  have slotAddr : reg t2 16 + 3136 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+4096+3136 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 3136) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 1 (by decide)).1
  let t3 := opf9462210 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 1 := by
    change u.mem.read64 (reg t2 16 + 3136) = _
    rw [slotAddr];exact Loaded.slotValue e (t := u) broad 1 (by decide)
  have loc0 : t1.pc = plus (b.thunk+p.slide) 0 := by
    change t1.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t1 (.adr true (.gpr 16) 4096) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t2.pc = plus (b.thunk+p.slide) 4 := by
    change t1.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3136)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t4) g (j := 1) (by decide) h.live api
  have resumeEq : plus p.entry 268 = resume .windowsArm p q := by rw [resume,link]
  have ready : Ready .windows p t4 (.api 1) q := by
    refine ⟨dest,h.live,h.sp,alignedFrame (os := .windows) g,resumeAt.trans resumeEq,?_,?_,params⟩
    · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
    · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)
  have parked : Parked .windows p s t4 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.sp,
      resumeAt.trans resumeEq,h.x18,h.vec,h.tp⟩
  refine ⟨t4,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad ⟨66,by decide⟩
    (.bl 3600) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op94000384_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 4096) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [opb0000010_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3136)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9462210_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _

theorem bridge_name_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 348 r d) (dest : (transfer .windowsArm q).dest = (.api 3))
    (link : (transfer .windowsArm q).resume = 352)
    (params : Arguments .windowsArm p (.api 3) (args u) u.mem.read8 (u.mem.readSized .W32 false) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 348 4 .none,bridge p ⟨0x14001dd10,[0x10,0x00,0x00,0xb0,0x10,0x12,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec20⟩ 0 4 false,bridge p ⟨0x14001dd10,[0x10,0x00,0x00,0xb0,0x10,0x12,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec20⟩ 4 4 true,bridge p ⟨0x14001dd10,[0x10,0x00,0x00,0xb0,0x10,0x12,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec20⟩ 8 4 false] t ∧ Arrival .windows p s t r d env 3 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x14001dd10,[0x10,0x00,0x00,0xb0,0x10,0x12,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec20⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .tail _ (.tail _ (.tail _ (.head _)))
  have destEq : plus p.entry 348+3540 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001cde0#64+l.slide)+348+3540 = 0x14001dd10#64+l.slide
    bv_omega
  let t1 := op94000375 u
  have pc0 : u.pc = plus p.entry 348 := atPC
  have ev0 : observe u (.bl 3540) = ⟨plus p.entry 348,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+3540 = _
    rw [pc0];exact destEq
  have resumeAt : reg t1 30 = plus p.entry 352 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+4096+3104 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 4096 = 0 := l.pageSlide
    have low : (0x14001d000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (5368827904+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x14001dd10#64+l.slide) &&& _) + _ + _ = 0x14001ec20#64+l.slide
    rw [show 0x14001dd10#64+l.slide = (0x14001d000#64+l.slide)+3344 by bv_omega,
      page _ _ (by decide) low]
    bv_omega
  let t2 := opb0000010 t1
  have slotAddr : reg t2 16 + 3104 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+4096+3104 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 3104) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 3 (by decide)).1
  let t3 := opf9461210 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 3 := by
    change u.mem.read64 (reg t2 16 + 3104) = _
    rw [slotAddr];exact Loaded.slotValue e (t := u) broad 3 (by decide)
  have loc0 : t1.pc = plus (b.thunk+p.slide) 0 := by
    change t1.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t1 (.adr true (.gpr 16) 4096) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t2.pc = plus (b.thunk+p.slide) 4 := by
    change t1.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3104)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t4) g (j := 3) (by decide) h.live api
  have resumeEq : plus p.entry 352 = resume .windowsArm p q := by rw [resume,link]
  have ready : Ready .windows p t4 (.api 3) q := by
    refine ⟨dest,h.live,h.sp,alignedFrame (os := .windows) g,resumeAt.trans resumeEq,?_,?_,params⟩
    · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
    · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)
  have parked : Parked .windows p s t4 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.sp,
      resumeAt.trans resumeEq,h.x18,h.vec,h.tp⟩
  refine ⟨t4,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad ⟨87,by decide⟩
    (.bl 3540) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op94000375_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 4096) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [opb0000010_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3104)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9461210_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _

end Quic.ShellUDP.Bind.ARM64.BindProof
