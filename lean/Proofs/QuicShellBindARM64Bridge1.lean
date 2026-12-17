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


theorem bridge_only_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 244 r d) (dest : (transfer .macosArm q).dest = (.api 1))
    (link : (transfer .macosArm q).resume = 248)
    (params : Arguments .macosArm p (.api 1) (args u) u.mem.read8 (u.mem.readSized .W32 false) q) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 244 4 .none,bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 0 4 false,bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 4 4 true,bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 8 4 false] t ∧ Arrival .macos p s t r d env 1 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩
  have mem : b ∈ (image .bind (profile .macos)).imports := .tail _ (.head _)
  have destEq : plus p.entry 244+33776 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x1000140f0#64+l.slide)+244+33776 = 0x10001c5d4#64+l.slide
    bv_omega
  let t1 := op940020fc u
  have pc0 : u.pc = plus p.entry 244 := atPC
  have ev0 : observe u (.bl 33776) = ⟨plus p.entry 244,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+33776 = _
    rw [pc0];exact destEq
  have resumeAt : reg t1 30 = plus p.entry 248 := by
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
  have resumeEq : plus p.entry 248 = resume .macosArm p q := by rw [resume,link]
  have ready : Ready .macos p t4 (.api 1) q := by
    refine ⟨dest,h.live,h.sp,alignedFrame (os := .macos) g,resumeAt.trans resumeEq,?_,?_,params⟩
    · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
    · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)
  have parked : Parked .macos p s t4 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.sp,
      resumeAt.trans resumeEq,h.x18,h.vec,h.tp⟩
  refine ⟨t4,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad ⟨61,by decide⟩
    (.bl 33776) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op940020fc_eq _ u]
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

theorem bridge_attach_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 340 r d) (dest : (transfer .macosArm q).dest = (.api 2))
    (link : (transfer .macosArm q).resume = 344)
    (params : Arguments .macosArm p (.api 2) (args u) u.mem.read8 (u.mem.readSized .W32 false) q) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 340 4 .none,bridge p ⟨0x10001c5c8,[0x70,0x00,0x00,0x90,0x10,0x4a,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028090⟩ 0 4 false,bridge p ⟨0x10001c5c8,[0x70,0x00,0x00,0x90,0x10,0x4a,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028090⟩ 4 4 true,bridge p ⟨0x10001c5c8,[0x70,0x00,0x00,0x90,0x10,0x4a,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028090⟩ 8 4 false] t ∧ Arrival .macos p s t r d env 2 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x10001c5c8,[0x70,0x00,0x00,0x90,0x10,0x4a,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028090⟩
  have mem : b ∈ (image .bind (profile .macos)).imports := .tail _ (.tail _ (.head _))
  have destEq : plus p.entry 340+33668 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x1000140f0#64+l.slide)+340+33668 = 0x10001c5c8#64+l.slide
    bv_omega
  let t1 := op940020e1 u
  have pc0 : u.pc = plus p.entry 340 := atPC
  have ev0 : observe u (.bl 33668) = ⟨plus p.entry 340,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+33668 = _
    rw [pc0];exact destEq
  have resumeAt : reg t1 30 = plus p.entry 344 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+49152+144 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 16384 = 0 := l.pageSlide
    have low : (0x10001c000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (4295081984+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x10001c5c8#64+l.slide) &&& _) + _ + _ = 0x100028090#64+l.slide
    rw [show 0x10001c5c8#64+l.slide = (0x10001c000#64+l.slide)+1480 by bv_omega,
      page _ _ (by decide) low]
    bv_omega
  let t2 := op90000070 t1
  have slotAddr : reg t2 16 + 144 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+49152+144 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 144) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 2 (by decide)).1
  let t3 := opf9404a10 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 2 := by
    change u.mem.read64 (reg t2 16 + 144) = _
    rw [slotAddr];exact Loaded.slotValue e (t := u) broad 2 (by decide)
  have loc0 : t1.pc = plus (b.thunk+p.slide) 0 := by
    change t1.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t1 (.adr true (.gpr 16) 49152) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t2.pc = plus (b.thunk+p.slide) 4 := by
    change t1.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 144)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t4) g (j := 2) (by decide) h.live api
  have resumeEq : plus p.entry 344 = resume .macosArm p q := by rw [resume,link]
  have ready : Ready .macos p t4 (.api 2) q := by
    refine ⟨dest,h.live,h.sp,alignedFrame (os := .macos) g,resumeAt.trans resumeEq,?_,?_,params⟩
    · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
    · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)
  have parked : Parked .macos p s t4 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.sp,
      resumeAt.trans resumeEq,h.x18,h.vec,h.tp⟩
  refine ⟨t4,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad ⟨85,by decide⟩
    (.bl 33668) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op940020e1_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 49152) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [op90000070_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 144)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9404a10_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _

theorem bridge_ioctl_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 160 r d) (dest : (transfer .windowsArm q).dest = (.api 6))
    (link : (transfer .windowsArm q).resume = 164)
    (params : Arguments .windowsArm p (.api 6) (args u) u.mem.read8 (u.mem.readSized .W32 false) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 160 4 .none,bridge p ⟨0x14001dcec,[0x10,0x00,0x00,0xb0,0x10,0x16,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec28⟩ 0 4 false,bridge p ⟨0x14001dcec,[0x10,0x00,0x00,0xb0,0x10,0x16,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec28⟩ 4 4 true,bridge p ⟨0x14001dcec,[0x10,0x00,0x00,0xb0,0x10,0x16,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec28⟩ 8 4 false] t ∧ Arrival .windows p s t r d env 6 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x14001dcec,[0x10,0x00,0x00,0xb0,0x10,0x16,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec28⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have destEq : plus p.entry 160+3692 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001cde0#64+l.slide)+160+3692 = 0x14001dcec#64+l.slide
    bv_omega
  let t1 := op9400039b u
  have pc0 : u.pc = plus p.entry 160 := atPC
  have ev0 : observe u (.bl 3692) = ⟨plus p.entry 160,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+3692 = _
    rw [pc0];exact destEq
  have resumeAt : reg t1 30 = plus p.entry 164 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+4096+3112 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 4096 = 0 := l.pageSlide
    have low : (0x14001d000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (5368827904+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x14001dcec#64+l.slide) &&& _) + _ + _ = 0x14001ec28#64+l.slide
    rw [show 0x14001dcec#64+l.slide = (0x14001d000#64+l.slide)+3308 by bv_omega,
      page _ _ (by decide) low]
    bv_omega
  let t2 := opb0000010 t1
  have slotAddr : reg t2 16 + 3112 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+4096+3112 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 3112) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 6 (by decide)).1
  let t3 := opf9461610 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 6 := by
    change u.mem.read64 (reg t2 16 + 3112) = _
    rw [slotAddr];exact Loaded.slotValue e (t := u) broad 6 (by decide)
  have loc0 : t1.pc = plus (b.thunk+p.slide) 0 := by
    change t1.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t1 (.adr true (.gpr 16) 4096) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t2.pc = plus (b.thunk+p.slide) 4 := by
    change t1.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3112)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t4) g (j := 6) (by decide) h.live api
  have resumeEq : plus p.entry 164 = resume .windowsArm p q := by rw [resume,link]
  have ready : Ready .windows p t4 (.api 6) q := by
    refine ⟨dest,h.live,h.sp,alignedFrame (os := .windows) g,resumeAt.trans resumeEq,?_,?_,params⟩
    · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
    · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)
  have parked : Parked .windows p s t4 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.sp,
      resumeAt.trans resumeEq,h.x18,h.vec,h.tp⟩
  refine ⟨t4,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad ⟨40,by decide⟩
    (.bl 3692) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op9400039b_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 4096) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [opb0000010_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3112)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9461610_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _

theorem bridge_send_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 288 r d) (dest : (transfer .windowsArm q).dest = (.api 1))
    (link : (transfer .windowsArm q).resume = 292)
    (params : Arguments .windowsArm p (.api 1) (args u) u.mem.read8 (u.mem.readSized .W32 false) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 288 4 .none,bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 0 4 false,bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 4 4 true,bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 8 4 false] t ∧ Arrival .windows p s t r d env 1 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .tail _ (.head _)
  have destEq : plus p.entry 288+3576 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001cde0#64+l.slide)+288+3576 = 0x14001dcf8#64+l.slide
    bv_omega
  let t1 := op9400037e u
  have pc0 : u.pc = plus p.entry 288 := atPC
  have ev0 : observe u (.bl 3576) = ⟨plus p.entry 288,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+3576 = _
    rw [pc0];exact destEq
  have resumeAt : reg t1 30 = plus p.entry 292 := by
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
  have resumeEq : plus p.entry 292 = resume .windowsArm p q := by rw [resume,link]
  have ready : Ready .windows p t4 (.api 1) q := by
    refine ⟨dest,h.live,h.sp,alignedFrame (os := .windows) g,resumeAt.trans resumeEq,?_,?_,params⟩
    · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
    · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)
  have parked : Parked .windows p s t4 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.sp,
      resumeAt.trans resumeEq,h.x18,h.vec,h.tp⟩
  refine ⟨t4,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad ⟨72,by decide⟩
    (.bl 3576) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op9400037e_eq _ u]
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

theorem bridge_close_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 432 r d) (dest : (transfer .windowsArm q).dest = (.api 4))
    (link : (transfer .windowsArm q).resume = 436)
    (params : Arguments .windowsArm p (.api 4) (args u) u.mem.read8 (u.mem.readSized .W32 false) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 432 4 .none,bridge p ⟨0x14001dd1c,[0x10,0x00,0x00,0xb0,0x10,0x0e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec18⟩ 0 4 false,bridge p ⟨0x14001dd1c,[0x10,0x00,0x00,0xb0,0x10,0x0e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec18⟩ 4 4 true,bridge p ⟨0x14001dd1c,[0x10,0x00,0x00,0xb0,0x10,0x0e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec18⟩ 8 4 false] t ∧ Arrival .windows p s t r d env 4 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x14001dd1c,[0x10,0x00,0x00,0xb0,0x10,0x0e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec18⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have destEq : plus p.entry 432+3468 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001cde0#64+l.slide)+432+3468 = 0x14001dd1c#64+l.slide
    bv_omega
  let t1 := op94000363 u
  have pc0 : u.pc = plus p.entry 432 := atPC
  have ev0 : observe u (.bl 3468) = ⟨plus p.entry 432,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+3468 = _
    rw [pc0];exact destEq
  have resumeAt : reg t1 30 = plus p.entry 436 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+4096+3096 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 4096 = 0 := l.pageSlide
    have low : (0x14001d000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (5368827904+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x14001dd1c#64+l.slide) &&& _) + _ + _ = 0x14001ec18#64+l.slide
    rw [show 0x14001dd1c#64+l.slide = (0x14001d000#64+l.slide)+3356 by bv_omega,
      page _ _ (by decide) low]
    bv_omega
  let t2 := opb0000010 t1
  have slotAddr : reg t2 16 + 3096 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+4096+3096 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 3096) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 4 (by decide)).1
  let t3 := opf9460e10 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 4 := by
    change u.mem.read64 (reg t2 16 + 3096) = _
    rw [slotAddr];exact Loaded.slotValue e (t := u) broad 4 (by decide)
  have loc0 : t1.pc = plus (b.thunk+p.slide) 0 := by
    change t1.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t1 (.adr true (.gpr 16) 4096) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t2.pc = plus (b.thunk+p.slide) 4 := by
    change t1.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3096)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t4) g (j := 4) (by decide) h.live api
  have resumeEq : plus p.entry 436 = resume .windowsArm p q := by rw [resume,link]
  have ready : Ready .windows p t4 (.api 4) q := by
    refine ⟨dest,h.live,h.sp,alignedFrame (os := .windows) g,resumeAt.trans resumeEq,?_,?_,params⟩
    · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
    · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)
  have parked : Parked .windows p s t4 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.sp,
      resumeAt.trans resumeEq,h.x18,h.vec,h.tp⟩
  refine ⟨t4,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad ⟨108,by decide⟩
    (.bl 3468) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op94000363_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 4096) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [opb0000010_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3096)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9460e10_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _

end Quic.ShellUDP.Bind.ARM64.BindProof
