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


theorem bridge_recv_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 284 r d) (dest : (transfer .macosArm q).dest = (.api 1))
    (link : (transfer .macosArm q).resume = 288)
    (params : Arguments .macosArm p (.api 1) (args u) u.mem.read8 (u.mem.readSized .W32 false) q) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 284 4 .none,bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 0 4 false,bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 4 4 true,bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 8 4 false] t ∧ Arrival .macos p s t r d env 1 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩
  have mem : b ∈ (image .bind (profile .macos)).imports := .tail _ (.head _)
  have destEq : plus p.entry 284+33736 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x1000140f0#64+l.slide)+284+33736 = 0x10001c5d4#64+l.slide
    bv_omega
  let t1 := op940020f2 u
  have pc0 : u.pc = plus p.entry 284 := atPC
  have ev0 : observe u (.bl 33736) = ⟨plus p.entry 284,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+33736 = _
    rw [pc0];exact destEq
  have resumeAt : reg t1 30 = plus p.entry 288 := by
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
  have resumeEq : plus p.entry 288 = resume .macosArm p q := by rw [resume,link]
  have ready : Ready .macos p t4 (.api 1) q := by
    refine ⟨dest,h.live,h.sp,alignedFrame (os := .macos) g,resumeAt.trans resumeEq,?_,?_,params⟩
    · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
    · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)
  have parked : Parked .macos p s t4 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.sp,
      resumeAt.trans resumeEq,h.x18,h.vec,h.tp⟩
  refine ⟨t4,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad ⟨71,by decide⟩
    (.bl 33736) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op940020f2_eq _ u]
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

theorem bridge_name_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 368 r d) (dest : (transfer .macosArm q).dest = (.api 3))
    (link : (transfer .macosArm q).resume = 372)
    (params : Arguments .macosArm p (.api 3) (args u) u.mem.read8 (u.mem.readSized .W32 false) q) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 368 4 .none,bridge p ⟨0x10001c5bc,[0x70,0x00,0x00,0x90,0x10,0x46,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028088⟩ 0 4 false,bridge p ⟨0x10001c5bc,[0x70,0x00,0x00,0x90,0x10,0x46,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028088⟩ 4 4 true,bridge p ⟨0x10001c5bc,[0x70,0x00,0x00,0x90,0x10,0x46,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028088⟩ 8 4 false] t ∧ Arrival .macos p s t r d env 3 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x10001c5bc,[0x70,0x00,0x00,0x90,0x10,0x46,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028088⟩
  have mem : b ∈ (image .bind (profile .macos)).imports := .tail _ (.tail _ (.tail _ (.head _)))
  have destEq : plus p.entry 368+33628 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x1000140f0#64+l.slide)+368+33628 = 0x10001c5bc#64+l.slide
    bv_omega
  let t1 := op940020d7 u
  have pc0 : u.pc = plus p.entry 368 := atPC
  have ev0 : observe u (.bl 33628) = ⟨plus p.entry 368,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+33628 = _
    rw [pc0];exact destEq
  have resumeAt : reg t1 30 = plus p.entry 372 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+49152+136 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 16384 = 0 := l.pageSlide
    have low : (0x10001c000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (4295081984+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x10001c5bc#64+l.slide) &&& _) + _ + _ = 0x100028088#64+l.slide
    rw [show 0x10001c5bc#64+l.slide = (0x10001c000#64+l.slide)+1468 by bv_omega,
      page _ _ (by decide) low]
    bv_omega
  let t2 := op90000070 t1
  have slotAddr : reg t2 16 + 136 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+49152+136 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 136) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 3 (by decide)).1
  let t3 := opf9404610 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 3 := by
    change u.mem.read64 (reg t2 16 + 136) = _
    rw [slotAddr];exact Loaded.slotValue e (t := u) broad 3 (by decide)
  have loc0 : t1.pc = plus (b.thunk+p.slide) 0 := by
    change t1.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t1 (.adr true (.gpr 16) 49152) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t2.pc = plus (b.thunk+p.slide) 4 := by
    change t1.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 136)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t4) g (j := 3) (by decide) h.live api
  have resumeEq : plus p.entry 372 = resume .macosArm p q := by rw [resume,link]
  have ready : Ready .macos p t4 (.api 3) q := by
    refine ⟨dest,h.live,h.sp,alignedFrame (os := .macos) g,resumeAt.trans resumeEq,?_,?_,params⟩
    · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
    · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)
  have parked : Parked .macos p s t4 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.sp,
      resumeAt.trans resumeEq,h.x18,h.vec,h.tp⟩
  refine ⟨t4,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad ⟨92,by decide⟩
    (.bl 33628) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op940020d7_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 49152) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [op90000070_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 136)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9404610_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _

theorem bridge_only_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 224 r d) (dest : (transfer .windowsArm q).dest = (.api 1))
    (link : (transfer .windowsArm q).resume = 228)
    (params : Arguments .windowsArm p (.api 1) (args u) u.mem.read8 (u.mem.readSized .W32 false) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 224 4 .none,bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 0 4 false,bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 4 4 true,bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 8 4 false] t ∧ Arrival .windows p s t r d env 1 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .tail _ (.head _)
  have destEq : plus p.entry 224+3640 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001cde0#64+l.slide)+224+3640 = 0x14001dcf8#64+l.slide
    bv_omega
  let t1 := op9400038e u
  have pc0 : u.pc = plus p.entry 224 := atPC
  have ev0 : observe u (.bl 3640) = ⟨plus p.entry 224,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+3640 = _
    rw [pc0];exact destEq
  have resumeAt : reg t1 30 = plus p.entry 228 := by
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
  have resumeEq : plus p.entry 228 = resume .windowsArm p q := by rw [resume,link]
  have ready : Ready .windows p t4 (.api 1) q := by
    refine ⟨dest,h.live,h.sp,alignedFrame (os := .windows) g,resumeAt.trans resumeEq,?_,?_,params⟩
    · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
    · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)
  have parked : Parked .windows p s t4 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.sp,
      resumeAt.trans resumeEq,h.x18,h.vec,h.tp⟩
  refine ⟨t4,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad ⟨56,by decide⟩
    (.bl 3640) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op9400038e_eq _ u]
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

theorem bridge_attach_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 320 r d) (dest : (transfer .windowsArm q).dest = (.api 2))
    (link : (transfer .windowsArm q).resume = 324)
    (params : Arguments .windowsArm p (.api 2) (args u) u.mem.read8 (u.mem.readSized .W32 false) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 320 4 .none,bridge p ⟨0x14001dd04,[0x10,0x00,0x00,0xb0,0x10,0x0a,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec10⟩ 0 4 false,bridge p ⟨0x14001dd04,[0x10,0x00,0x00,0xb0,0x10,0x0a,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec10⟩ 4 4 true,bridge p ⟨0x14001dd04,[0x10,0x00,0x00,0xb0,0x10,0x0a,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec10⟩ 8 4 false] t ∧ Arrival .windows p s t r d env 2 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x14001dd04,[0x10,0x00,0x00,0xb0,0x10,0x0a,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec10⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .tail _ (.tail _ (.head _))
  have destEq : plus p.entry 320+3556 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001cde0#64+l.slide)+320+3556 = 0x14001dd04#64+l.slide
    bv_omega
  let t1 := op94000379 u
  have pc0 : u.pc = plus p.entry 320 := atPC
  have ev0 : observe u (.bl 3556) = ⟨plus p.entry 320,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+3556 = _
    rw [pc0];exact destEq
  have resumeAt : reg t1 30 = plus p.entry 324 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+4096+3088 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 4096 = 0 := l.pageSlide
    have low : (0x14001d000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (5368827904+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x14001dd04#64+l.slide) &&& _) + _ + _ = 0x14001ec10#64+l.slide
    rw [show 0x14001dd04#64+l.slide = (0x14001d000#64+l.slide)+3332 by bv_omega,
      page _ _ (by decide) low]
    bv_omega
  let t2 := opb0000010 t1
  have slotAddr : reg t2 16 + 3088 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+4096+3088 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 3088) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 2 (by decide)).1
  let t3 := opf9460a10 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 2 := by
    change u.mem.read64 (reg t2 16 + 3088) = _
    rw [slotAddr];exact Loaded.slotValue e (t := u) broad 2 (by decide)
  have loc0 : t1.pc = plus (b.thunk+p.slide) 0 := by
    change t1.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t1 (.adr true (.gpr 16) 4096) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t2.pc = plus (b.thunk+p.slide) 4 := by
    change t1.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3088)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t4) g (j := 2) (by decide) h.live api
  have resumeEq : plus p.entry 324 = resume .windowsArm p q := by rw [resume,link]
  have ready : Ready .windows p t4 (.api 2) q := by
    refine ⟨dest,h.live,h.sp,alignedFrame (os := .windows) g,resumeAt.trans resumeEq,?_,?_,params⟩
    · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
    · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)
  have parked : Parked .windows p s t4 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.sp,
      resumeAt.trans resumeEq,h.x18,h.vec,h.tp⟩
  refine ⟨t4,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad ⟨80,by decide⟩
    (.bl 3556) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op94000379_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 4096) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [opb0000010_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3088)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9460a10_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _

theorem bridge_cleanup_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 440 r d) (dest : (transfer .windowsArm q).dest = (.api 5))
    (link : (transfer .windowsArm q).resume = 444)
    (params : Arguments .windowsArm p (.api 5) (args u) u.mem.read8 (u.mem.readSized .W32 false) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 440 4 .none,bridge p ⟨0x14001dd28,[0x10,0x00,0x00,0xb0,0x10,0xfa,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebf0⟩ 0 4 false,bridge p ⟨0x14001dd28,[0x10,0x00,0x00,0xb0,0x10,0xfa,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebf0⟩ 4 4 true,bridge p ⟨0x14001dd28,[0x10,0x00,0x00,0xb0,0x10,0xfa,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebf0⟩ 8 4 false] t ∧ Arrival .windows p s t r d env 5 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x14001dd28,[0x10,0x00,0x00,0xb0,0x10,0xfa,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebf0⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have destEq : plus p.entry 440+3472 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001cde0#64+l.slide)+440+3472 = 0x14001dd28#64+l.slide
    bv_omega
  let t1 := op94000364 u
  have pc0 : u.pc = plus p.entry 440 := atPC
  have ev0 : observe u (.bl 3472) = ⟨plus p.entry 440,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+3472 = _
    rw [pc0];exact destEq
  have resumeAt : reg t1 30 = plus p.entry 444 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+4096+3056 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 4096 = 0 := l.pageSlide
    have low : (0x14001d000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (5368827904+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x14001dd28#64+l.slide) &&& _) + _ + _ = 0x14001ebf0#64+l.slide
    rw [show 0x14001dd28#64+l.slide = (0x14001d000#64+l.slide)+3368 by bv_omega,
      page _ _ (by decide) low]
    bv_omega
  let t2 := opb0000010 t1
  have slotAddr : reg t2 16 + 3056 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+4096+3056 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 3056) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 5 (by decide)).1
  let t3 := opf945fa10 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 5 := by
    change u.mem.read64 (reg t2 16 + 3056) = _
    rw [slotAddr];exact Loaded.slotValue e (t := u) broad 5 (by decide)
  have loc0 : t1.pc = plus (b.thunk+p.slide) 0 := by
    change t1.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t1 (.adr true (.gpr 16) 4096) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t2.pc = plus (b.thunk+p.slide) 4 := by
    change t1.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3056)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t4) g (j := 5) (by decide) h.live api
  have resumeEq : plus p.entry 444 = resume .windowsArm p q := by rw [resume,link]
  have ready : Ready .windows p t4 (.api 5) q := by
    refine ⟨dest,h.live,h.sp,alignedFrame (os := .windows) g,resumeAt.trans resumeEq,?_,?_,params⟩
    · exact fun v n room => h.broad.readable _ _ (e.stackRead v n room)
    · exact fun v n room => (h.broad.writeable _ _).trans (e.stackWrite v n room)
  have parked : Parked .windows p s t4 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.sp,
      resumeAt.trans resumeEq,h.x18,h.vec,h.tp⟩
  refine ⟨t4,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad ⟨110,by decide⟩
    (.bl 3472) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op94000364_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 4096) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [opb0000010_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3056)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf945fa10_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _

end Quic.ShellUDP.Bind.ARM64.BindProof
