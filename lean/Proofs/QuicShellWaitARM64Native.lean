import Proofs.QuicShellWaitARM64Sample



namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def Permitted (os : OS) (p : Key) (u : State) (port : Port) :=
  ∀ d ∈ [array os u port,interval os u],
    d.size ≠ 0 → d.Valid ∧ u.mem.canWrite d.base d.size = true ∧ u.mem.canRead d.base d.size = true

structure TransferOK (os : OS) (p : Key) (w : Resources) (s u t : State) (port : Port) (q : Query) : Prop where
  early : (engine os p).pc t ≠ some p.ret
  gate : (engine os p).step t = some (.native none port)
  call : Calling os p w s t port q
  frame : MemoryFrame (area os p) u.mem t.mem
  params : args t = args u
  delay : reg t 23 = reg u 23


theorem transfer_macos_0 {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (h : Armed .macos p s w u) (atPC : u.pc = plus p.entry 40) (q : Query)
    (resumePC : Wait.resume .macosArm q = 44)
    (params :   Wait.Arguments .macosArm p .first (args u)
      u.mem.read64 u.mem.read32 q)
    (allowed : Permitted .macos p u .first) :
    ∃ t, Segment (engine .macos p) p.ret u
      [cpu .wait .macosArm p 40 4 .none,bridge p ⟨0x10001c55c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 0 4 false,bridge p ⟨0x10001c55c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 4 4 true,bridge p ⟨0x10001c55c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 8 4 false] t ∧ TransferOK .macos p w s u t .first q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x10001c55c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩
  have mem : b ∈ (image .wait (profile .macos)).imports := .head _
  have destEq : plus p.entry 40+32980 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014460#64+l.slide)+40+32980 = 0x10001c55c#64+l.slide
    bv_omega
  let t1 := op94002035 u
  have pc0 : u.pc = plus p.entry 40 := atPC
  have ev0 : observe u (.bl 32980) = ⟨plus p.entry 40,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+32980 = _
    rw [pc0];exact destEq
  have resume : reg t1 30 = plus p.entry 44 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+49152+104 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 16384 = 0 := l.pageSlide
    have low : (0x10001c000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (4295081984+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x10001c55c#64+l.slide) &&& _) + _ + _ = 0x100028068#64+l.slide
    rw [show 0x10001c55c#64+l.slide = (0x10001c000#64+l.slide)+1372 by bv_omega,
      Quic.Winsock.ARM64.page _ _ (by decide) low]
    bv_omega
  let t2 := op90000070 t1
  have slotAddr : reg t2 16 + 104 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+49152+104 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 104) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 0 (by decide)).1
  let t3 := opf9403610 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 0 := by
    change u.mem.read64 (reg t2 16 + 104) = _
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
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 104)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  have gate : (engine .macos p).step t4 = some (.native none .first) := by
    have live : t4.status = .Running := h.live
    change advance .wait .macosArm p t4 = _
    simp [advance,live,api,platform]
  have early : (engine .macos p).pc t4 ≠ some p.ret :=
    fun eq => (g.external (by decide) 0 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .macos p t4 .first q := by
    refine ⟨h.live,h.sp,alignedFrame g,?_,allowed,params⟩
    change reg t1 30 = plus p.entry (Wait.resume .macosArm q)
    rw [resumePC];exact resume
  refine ⟨t4,?_,⟨early,gate,⟨by decide,ready,h.broad,h.stored,h.arg,h.deadline,h.x18,h.vec,h.tp⟩,
    MemoryFrame.refl _ _,rfl,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad ⟨10,by decide⟩
    (.bl 32980) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op94002035_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 49152) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [op90000070_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 104)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9403610_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _


theorem transfer_macos_1 {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (h : Armed .macos p s w u) (atPC : u.pc = plus p.entry 156) (q : Query)
    (resumePC : Wait.resume .macosArm q = 160)
    (params :   Wait.Arguments .macosArm p .second (args u)
      u.mem.read64 u.mem.read32 q)
    (allowed : Permitted .macos p u .second) :
    ∃ t, Segment (engine .macos p) p.ret u
      [cpu .wait .macosArm p 156 4 .none,bridge p ⟨0x10001c568,[0x70,0x00,0x00,0x90,0x10,0x3a,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028070⟩ 0 4 false,bridge p ⟨0x10001c568,[0x70,0x00,0x00,0x90,0x10,0x3a,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028070⟩ 4 4 true,bridge p ⟨0x10001c568,[0x70,0x00,0x00,0x90,0x10,0x3a,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028070⟩ 8 4 false] t ∧ TransferOK .macos p w s u t .second q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x10001c568,[0x70,0x00,0x00,0x90,0x10,0x3a,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028070⟩
  have mem : b ∈ (image .wait (profile .macos)).imports := .tail _ (.head _)
  have destEq : plus p.entry 156+32876 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014460#64+l.slide)+156+32876 = 0x10001c568#64+l.slide
    bv_omega
  let t1 := op9400201b u
  have pc0 : u.pc = plus p.entry 156 := atPC
  have ev0 : observe u (.bl 32876) = ⟨plus p.entry 156,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+32876 = _
    rw [pc0];exact destEq
  have resume : reg t1 30 = plus p.entry 160 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+49152+112 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 16384 = 0 := l.pageSlide
    have low : (0x10001c000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (4295081984+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x10001c568#64+l.slide) &&& _) + _ + _ = 0x100028070#64+l.slide
    rw [show 0x10001c568#64+l.slide = (0x10001c000#64+l.slide)+1384 by bv_omega,
      Quic.Winsock.ARM64.page _ _ (by decide) low]
    bv_omega
  let t2 := op90000070 t1
  have slotAddr : reg t2 16 + 112 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+49152+112 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 112) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 1 (by decide)).1
  let t3 := opf9403a10 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 1 := by
    change u.mem.read64 (reg t2 16 + 112) = _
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
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 112)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  have gate : (engine .macos p).step t4 = some (.native none .second) := by
    have live : t4.status = .Running := h.live
    change advance .wait .macosArm p t4 = _
    have diff : p.api 1 ≠ p.api 0 := (g.distinct (by decide)).symm
    simp [advance,live,api,platform,diff]
  have early : (engine .macos p).pc t4 ≠ some p.ret :=
    fun eq => (g.external (by decide) 1 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .macos p t4 .second q := by
    refine ⟨h.live,h.sp,alignedFrame g,?_,allowed,params⟩
    change reg t1 30 = plus p.entry (Wait.resume .macosArm q)
    rw [resumePC];exact resume
  refine ⟨t4,?_,⟨early,gate,⟨by decide,ready,h.broad,h.stored,h.arg,h.deadline,h.x18,h.vec,h.tp⟩,
    MemoryFrame.refl _ _,rfl,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad ⟨39,by decide⟩
    (.bl 32876) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op9400201b_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 49152) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [op90000070_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 112)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9403a10_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _


theorem transfer_windows_1 {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (h : Armed .windows p s w u) (atPC : u.pc = plus p.entry 156) (q : Query)
    (resumePC : Wait.resume .windowsArm q = 160)
    (params :   Wait.Arguments .windowsArm p .first (args u)
      u.mem.read64 u.mem.read32 q)
    (allowed : Permitted .windows p u .first) :
    ∃ t, Segment (engine .windows p) p.ret u
      [cpu .wait .windowsArm p 156 4 .none,bridge p ⟨0x14001dcfc,[0x10,0x00,0x00,0xb0,0x10,0x02,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec00⟩ 0 4 false,bridge p ⟨0x14001dcfc,[0x10,0x00,0x00,0xb0,0x10,0x02,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec00⟩ 4 4 true,bridge p ⟨0x14001dcfc,[0x10,0x00,0x00,0xb0,0x10,0x02,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec00⟩ 8 4 false] t ∧ TransferOK .windows p w s u t .first q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x14001dcfc,[0x10,0x00,0x00,0xb0,0x10,0x02,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec00⟩
  have mem : b ∈ (image .wait (profile .windows)).imports := .head _
  have destEq : plus p.entry 156+2864 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001d130#64+l.slide)+156+2864 = 0x14001dcfc#64+l.slide
    bv_omega
  let t1 := op940002cc u
  have pc0 : u.pc = plus p.entry 156 := atPC
  have ev0 : observe u (.bl 2864) = ⟨plus p.entry 156,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+2864 = _
    rw [pc0];exact destEq
  have resume : reg t1 30 = plus p.entry 160 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+4096+3072 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 4096 = 0 := l.pageSlide
    have low : (0x14001d000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (5368827904+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x14001dcfc#64+l.slide) &&& _) + _ + _ = 0x14001ec00#64+l.slide
    rw [show 0x14001dcfc#64+l.slide = (0x14001d000#64+l.slide)+3324 by bv_omega,
      Quic.Winsock.ARM64.page _ _ (by decide) low]
    bv_omega
  let t2 := opb0000010 t1
  have slotAddr : reg t2 16 + 3072 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+4096+3072 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 3072) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 0 (by decide)).1
  let t3 := opf9460210 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 0 := by
    change u.mem.read64 (reg t2 16 + 3072) = _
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
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3072)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  have gate : (engine .windows p).step t4 = some (.native none .first) := by
    have live : t4.status = .Running := h.live
    change advance .wait .windowsArm p t4 = _
    simp [advance,live,api,platform]
  have early : (engine .windows p).pc t4 ≠ some p.ret :=
    fun eq => (g.external (by decide) 0 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .windows p t4 .first q := by
    refine ⟨h.live,h.sp,alignedFrame g,?_,allowed,params⟩
    change reg t1 30 = plus p.entry (Wait.resume .windowsArm q)
    rw [resumePC];exact resume
  refine ⟨t4,?_,⟨early,gate,⟨by decide,ready,h.broad,h.stored,h.arg,h.deadline,h.x18,h.vec,h.tp⟩,
    MemoryFrame.refl _ _,rfl,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad ⟨39,by decide⟩
    (.bl 2864) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op940002cc_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 4096) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [opb0000010_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3072)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9460210_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _


theorem transfer_windows_2 {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (h : Armed .windows p s w u) (atPC : u.pc = plus p.entry 172) (q : Query)
    (resumePC : Wait.resume .windowsArm q = 176)
    (params :   Wait.Arguments .windowsArm p .second (args u)
      u.mem.read64 u.mem.read32 q)
    (allowed : Permitted .windows p u .second) :
    ∃ t, Segment (engine .windows p) p.ret u
      [cpu .wait .windowsArm p 172 4 .none,bridge p ⟨0x14001dc54,[0x10,0x00,0x00,0xb0,0x10,0xea,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebd0⟩ 0 4 false,bridge p ⟨0x14001dc54,[0x10,0x00,0x00,0xb0,0x10,0xea,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebd0⟩ 4 4 true,bridge p ⟨0x14001dc54,[0x10,0x00,0x00,0xb0,0x10,0xea,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebd0⟩ 8 4 false] t ∧ TransferOK .windows p w s u t .second q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x14001dc54,[0x10,0x00,0x00,0xb0,0x10,0xea,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebd0⟩
  have mem : b ∈ (image .wait (profile .windows)).imports := .tail _ (.head _)
  have destEq : plus p.entry 172+2680 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001d130#64+l.slide)+172+2680 = 0x14001dc54#64+l.slide
    bv_omega
  let t1 := op9400029e u
  have pc0 : u.pc = plus p.entry 172 := atPC
  have ev0 : observe u (.bl 2680) = ⟨plus p.entry 172,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+2680 = _
    rw [pc0];exact destEq
  have resume : reg t1 30 = plus p.entry 176 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+4096+3024 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 4096 = 0 := l.pageSlide
    have low : (0x14001d000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (5368827904+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x14001dc54#64+l.slide) &&& _) + _ + _ = 0x14001ebd0#64+l.slide
    rw [show 0x14001dc54#64+l.slide = (0x14001d000#64+l.slide)+3156 by bv_omega,
      Quic.Winsock.ARM64.page _ _ (by decide) low]
    bv_omega
  let t2 := opb0000010 t1
  have slotAddr : reg t2 16 + 3024 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+4096+3024 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 3024) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 1 (by decide)).1
  let t3 := opf945ea10 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 1 := by
    change u.mem.read64 (reg t2 16 + 3024) = _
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
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3024)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  have gate : (engine .windows p).step t4 = some (.native none .second) := by
    have live : t4.status = .Running := h.live
    change advance .wait .windowsArm p t4 = _
    have diff : p.api 1 ≠ p.api 0 := (g.distinct (by decide)).symm
    simp [advance,live,api,platform,diff]
  have early : (engine .windows p).pc t4 ≠ some p.ret :=
    fun eq => (g.external (by decide) 1 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .windows p t4 .second q := by
    refine ⟨h.live,h.sp,alignedFrame g,?_,allowed,params⟩
    change reg t1 30 = plus p.entry (Wait.resume .windowsArm q)
    rw [resumePC];exact resume
  refine ⟨t4,?_,⟨early,gate,⟨by decide,ready,h.broad,h.stored,h.arg,h.deadline,h.x18,h.vec,h.tp⟩,
    MemoryFrame.refl _ _,rfl,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad ⟨43,by decide⟩
    (.bl 2680) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op9400029e_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 4096) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [opb0000010_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3024)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf945ea10_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _


end Quic.ShellTime.ARM64.WaitProof
