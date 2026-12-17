import Proofs.QuicShellClockARM64Output

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open ClockProof (engine model Reply area Ready destination)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 640000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def Permitted (os : OS) (p : Key) (u : State) (port : Port) :=
  let d := destination os u port
  d.size ≠ 0 → d.Valid ∧ u.mem.canWrite d.base d.size = true

structure TransferOK (os : OS) (p : Key) (s u t : State) (port : Port) (q : Query) : Prop where
  early : (engine os p).pc t ≠ some p.ret
  gate : (engine os p).step t = some (.native none port)
  call : Calling os p s t port q
  frame : MemoryFrame (area os p) u.mem t.mem
  dst : destination os t port = destination os u port


theorem transfer_macos_0 {l : Load .macosArm} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.pc = plus p.entry 40) (q : Query)
    (resumePC : Clock.resume .macosArm q = 44)
    (params : Clock.Arguments .macosArm p .first (args u) q)
    (allowed : Permitted .macos p u .first) :
    ∃ t, Segment (engine .macos p) p.ret u
      [cpu .clock .macosArm p 40 4 .none,bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 0 4 false,bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 4 4 true,bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 8 4 false] t ∧ TransferOK .macos p s u t .first q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩
  have mem : b ∈ (image .clock (profile .macos)).imports := .head _
  have destEq : plus p.entry 40+32788 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014550#64+l.slide)+40+32788 = 0x10001c58c#64+l.slide
    bv_omega
  let t1 := op94002005 u
  have pc0 : u.pc = plus p.entry 40 := atPC
  have ev0 : observe u (.bl 32788) = ⟨plus p.entry 40,4,Operand.data .clock .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+32788 = _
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
    change ((0x10001c58c#64+l.slide) &&& _) + _ + _ = 0x100028068#64+l.slide
    rw [show 0x10001c58c#64+l.slide = (0x10001c000#64+l.slide)+1420 by bv_omega,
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
    rw [slotAddr];exact e.slotValue (t := u) broad 0 (by decide)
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
    change advance .clock .macosArm p t4 = _
    simp [advance,live,api,platform]
  have early : (engine .macos p).pc t4 ≠ some p.ret :=
    fun eq => (g.external (by decide) 0 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .macos p t4 .first q := by
    refine ⟨h.live,h.sp,alignedFrame g,?_,allowed,params⟩
    change reg t1 30 = plus p.entry (Clock.resume .macosArm q)
    rw [resumePC];exact resume
  refine ⟨t4,?_,⟨early,gate,⟨by decide,ready,h.broad,h.stored,h.arg,h.error,h.x18,h.vec,h.tp⟩,
    MemoryFrame.refl _ _,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad ⟨10,by decide⟩
    (.bl 32788) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op94002005_eq _ u]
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


theorem transfer_macos_1 {l : Load .macosArm} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.pc = plus p.entry 64) (q : Query)
    (resumePC : Clock.resume .macosArm q = 68)
    (params : Clock.Arguments .macosArm p .first (args u) q)
    (allowed : Permitted .macos p u .first) :
    ∃ t, Segment (engine .macos p) p.ret u
      [cpu .clock .macosArm p 64 4 .none,bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 0 4 false,bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 4 4 true,bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 8 4 false] t ∧ TransferOK .macos p s u t .first q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩
  have mem : b ∈ (image .clock (profile .macos)).imports := .head _
  have destEq : plus p.entry 64+32764 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014550#64+l.slide)+64+32764 = 0x10001c58c#64+l.slide
    bv_omega
  let t1 := op94001fff u
  have pc0 : u.pc = plus p.entry 64 := atPC
  have ev0 : observe u (.bl 32764) = ⟨plus p.entry 64,4,Operand.data .clock .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+32764 = _
    rw [pc0];exact destEq
  have resume : reg t1 30 = plus p.entry 68 := by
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
    change ((0x10001c58c#64+l.slide) &&& _) + _ + _ = 0x100028068#64+l.slide
    rw [show 0x10001c58c#64+l.slide = (0x10001c000#64+l.slide)+1420 by bv_omega,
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
    rw [slotAddr];exact e.slotValue (t := u) broad 0 (by decide)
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
    change advance .clock .macosArm p t4 = _
    simp [advance,live,api,platform]
  have early : (engine .macos p).pc t4 ≠ some p.ret :=
    fun eq => (g.external (by decide) 0 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .macos p t4 .first q := by
    refine ⟨h.live,h.sp,alignedFrame g,?_,allowed,params⟩
    change reg t1 30 = plus p.entry (Clock.resume .macosArm q)
    rw [resumePC];exact resume
  refine ⟨t4,?_,⟨early,gate,⟨by decide,ready,h.broad,h.stored,h.arg,h.error,h.x18,h.vec,h.tp⟩,
    MemoryFrame.refl _ _,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad ⟨16,by decide⟩
    (.bl 32764) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op94001fff_eq _ u]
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


theorem transfer_macos_2 {l : Load .macosArm} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.pc = plus p.entry 96) (q : Query)
    (resumePC : Clock.resume .macosArm q = 100)
    (params : Clock.Arguments .macosArm p .second (args u) q)
    (allowed : Permitted .macos p u .second) :
    ∃ t, Segment (engine .macos p) p.ret u
      [cpu .clock .macosArm p 96 4 .none,bridge p ⟨0x10001c580,[0x70,0x00,0x00,0x90,0x10,0x32,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028060⟩ 0 4 false,bridge p ⟨0x10001c580,[0x70,0x00,0x00,0x90,0x10,0x32,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028060⟩ 4 4 true,bridge p ⟨0x10001c580,[0x70,0x00,0x00,0x90,0x10,0x32,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028060⟩ 8 4 false] t ∧ TransferOK .macos p s u t .second q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x10001c580,[0x70,0x00,0x00,0x90,0x10,0x32,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028060⟩
  have mem : b ∈ (image .clock (profile .macos)).imports := .tail _ (.head _)
  have destEq : plus p.entry 96+32720 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014550#64+l.slide)+96+32720 = 0x10001c580#64+l.slide
    bv_omega
  let t1 := op94001ff4 u
  have pc0 : u.pc = plus p.entry 96 := atPC
  have ev0 : observe u (.bl 32720) = ⟨plus p.entry 96,4,Operand.data .clock .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+32720 = _
    rw [pc0];exact destEq
  have resume : reg t1 30 = plus p.entry 100 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+49152+96 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 16384 = 0 := l.pageSlide
    have low : (0x10001c000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (4295081984+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x10001c580#64+l.slide) &&& _) + _ + _ = 0x100028060#64+l.slide
    rw [show 0x10001c580#64+l.slide = (0x10001c000#64+l.slide)+1408 by bv_omega,
      Quic.Winsock.ARM64.page _ _ (by decide) low]
    bv_omega
  let t2 := op90000070 t1
  have slotAddr : reg t2 16 + 96 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+49152+96 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 96) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 1 (by decide)).1
  let t3 := opf9403210 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 1 := by
    change u.mem.read64 (reg t2 16 + 96) = _
    rw [slotAddr];exact e.slotValue (t := u) broad 1 (by decide)
  have loc0 : t1.pc = plus (b.thunk+p.slide) 0 := by
    change t1.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t1 (.adr true (.gpr 16) 49152) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t2.pc = plus (b.thunk+p.slide) 4 := by
    change t1.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 96)) =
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
    change advance .clock .macosArm p t4 = _
    have diff : p.api 1 ≠ p.api 0 := (g.distinct (by decide)).symm
    simp [advance,live,api,platform,diff]
  have early : (engine .macos p).pc t4 ≠ some p.ret :=
    fun eq => (g.external (by decide) 1 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .macos p t4 .second q := by
    refine ⟨h.live,h.sp,alignedFrame g,?_,allowed,params⟩
    change reg t1 30 = plus p.entry (Clock.resume .macosArm q)
    rw [resumePC];exact resume
  refine ⟨t4,?_,⟨early,gate,⟨by decide,ready,h.broad,h.stored,h.arg,h.error,h.x18,h.vec,h.tp⟩,
    MemoryFrame.refl _ _,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad ⟨24,by decide⟩
    (.bl 32720) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op94001ff4_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 49152) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [op90000070_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 96)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9403210_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _


theorem transfer_windows_1 {l : Load .windowsArm} (e : Loaded .clock .windows l p s)
    (h : Active .windows p s u) (atPC : u.pc = plus p.entry 48) (q : Query)
    (resumePC : Clock.resume .windowsArm q = 52)
    (params : Clock.Arguments .windowsArm p .first (args u) q)
    (allowed : Permitted .windows p u .first) :
    ∃ t, Segment (engine .windows p) p.ret u
      [cpu .clock .windowsArm p 48 4 .none,bridge p ⟨0x14001dd58,[0x10,0x00,0x00,0xb0,0x10,0xda,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebb0⟩ 0 4 false,bridge p ⟨0x14001dd58,[0x10,0x00,0x00,0xb0,0x10,0xda,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebb0⟩ 4 4 true,bridge p ⟨0x14001dd58,[0x10,0x00,0x00,0xb0,0x10,0xda,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebb0⟩ 8 4 false] t ∧ TransferOK .windows p s u t .first q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x14001dd58,[0x10,0x00,0x00,0xb0,0x10,0xda,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebb0⟩
  have mem : b ∈ (image .clock (profile .windows)).imports := .head _
  have destEq : plus p.entry 48+2776 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001d250#64+l.slide)+48+2776 = 0x14001dd58#64+l.slide
    bv_omega
  let t1 := op940002b6 u
  have pc0 : u.pc = plus p.entry 48 := atPC
  have ev0 : observe u (.bl 2776) = ⟨plus p.entry 48,4,Operand.data .clock .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+2776 = _
    rw [pc0];exact destEq
  have resume : reg t1 30 = plus p.entry 52 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+4096+2992 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 4096 = 0 := l.pageSlide
    have low : (0x14001d000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (5368827904+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x14001dd58#64+l.slide) &&& _) + _ + _ = 0x14001ebb0#64+l.slide
    rw [show 0x14001dd58#64+l.slide = (0x14001d000#64+l.slide)+3416 by bv_omega,
      Quic.Winsock.ARM64.page _ _ (by decide) low]
    bv_omega
  let t2 := opb0000010 t1
  have slotAddr : reg t2 16 + 2992 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+4096+2992 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 2992) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 0 (by decide)).1
  let t3 := opf945da10 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 0 := by
    change u.mem.read64 (reg t2 16 + 2992) = _
    rw [slotAddr];exact e.slotValue (t := u) broad 0 (by decide)
  have loc0 : t1.pc = plus (b.thunk+p.slide) 0 := by
    change t1.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t1 (.adr true (.gpr 16) 4096) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t2.pc = plus (b.thunk+p.slide) 4 := by
    change t1.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 2992)) =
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
    change advance .clock .windowsArm p t4 = _
    simp [advance,live,api,platform]
  have early : (engine .windows p).pc t4 ≠ some p.ret :=
    fun eq => (g.external (by decide) 0 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .windows p t4 .first q := by
    refine ⟨h.live,h.sp,alignedFrame g,?_,allowed,params⟩
    change reg t1 30 = plus p.entry (Clock.resume .windowsArm q)
    rw [resumePC];exact resume
  refine ⟨t4,?_,⟨early,gate,⟨by decide,ready,h.broad,h.stored,h.arg,h.error,h.x18,h.vec,h.tp⟩,
    MemoryFrame.refl _ _,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad ⟨12,by decide⟩
    (.bl 2776) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op940002b6_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 4096) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [opb0000010_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 2992)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf945da10_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _


theorem transfer_windows_2 {l : Load .windowsArm} (e : Loaded .clock .windows l p s)
    (h : Active .windows p s u) (atPC : u.pc = plus p.entry 108) (q : Query)
    (resumePC : Clock.resume .windowsArm q = 112)
    (params : Clock.Arguments .windowsArm p .second (args u) q)
    (allowed : Permitted .windows p u .second) :
    ∃ t, Segment (engine .windows p) p.ret u
      [cpu .clock .windowsArm p 108 4 .none,bridge p ⟨0x14001dd64,[0x10,0x00,0x00,0xb0,0x10,0x2e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec58⟩ 0 4 false,bridge p ⟨0x14001dd64,[0x10,0x00,0x00,0xb0,0x10,0x2e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec58⟩ 4 4 true,bridge p ⟨0x14001dd64,[0x10,0x00,0x00,0xb0,0x10,0x2e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec58⟩ 8 4 false] t ∧ TransferOK .windows p s u t .second q := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x14001dd64,[0x10,0x00,0x00,0xb0,0x10,0x2e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec58⟩
  have mem : b ∈ (image .clock (profile .windows)).imports := .tail _ (.head _)
  have destEq : plus p.entry 108+2728 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001d250#64+l.slide)+108+2728 = 0x14001dd64#64+l.slide
    bv_omega
  let t1 := op940002aa u
  have pc0 : u.pc = plus p.entry 108 := atPC
  have ev0 : observe u (.bl 2728) = ⟨plus p.entry 108,4,Operand.data .clock .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+2728 = _
    rw [pc0];exact destEq
  have resume : reg t1 30 = plus p.entry 112 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+4096+3160 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 4096 = 0 := l.pageSlide
    have low : (0x14001d000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (5368827904+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x14001dd64#64+l.slide) &&& _) + _ + _ = 0x14001ec58#64+l.slide
    rw [show 0x14001dd64#64+l.slide = (0x14001d000#64+l.slide)+3428 by bv_omega,
      Quic.Winsock.ARM64.page _ _ (by decide) low]
    bv_omega
  let t2 := opb0000010 t1
  have slotAddr : reg t2 16 + 3160 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+4096+3160 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 3160) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 1 (by decide)).1
  let t3 := opf9462e10 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 1 := by
    change u.mem.read64 (reg t2 16 + 3160) = _
    rw [slotAddr];exact e.slotValue (t := u) broad 1 (by decide)
  have loc0 : t1.pc = plus (b.thunk+p.slide) 0 := by
    change t1.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t1 (.adr true (.gpr 16) 4096) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t2.pc = plus (b.thunk+p.slide) 4 := by
    change t1.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3160)) =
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
    change advance .clock .windowsArm p t4 = _
    have diff : p.api 1 ≠ p.api 0 := (g.distinct (by decide)).symm
    simp [advance,live,api,platform,diff]
  have early : (engine .windows p).pc t4 ≠ some p.ret :=
    fun eq => (g.external (by decide) 1 (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .windows p t4 .second q := by
    refine ⟨h.live,h.sp,alignedFrame g,?_,allowed,params⟩
    change reg t1 30 = plus p.entry (Clock.resume .windowsArm q)
    rw [resumePC];exact resume
  refine ⟨t4,?_,⟨early,gate,⟨by decide,ready,h.broad,h.stored,h.arg,h.error,h.x18,h.vec,h.tp⟩,
    MemoryFrame.refl _ _,rfl⟩⟩
  refine congrStep (bodyStep (t := u) e broad ⟨27,by decide⟩
    (.bl 2728) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op940002aa_eq _ u]
  refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 4096) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [opb0000010_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3160)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9462e10_eq _ t2 grant]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t3]
  exact .nil _


end Quic.ShellTime.ARM64
