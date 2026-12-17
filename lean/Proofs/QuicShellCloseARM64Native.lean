import Proofs.QuicShellCloseARM64Decode
import Proofs.QuicShellCloseARM64Syscall

namespace Quic.ShellClose.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 730000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false

theorem prepare_macos {l : Load .macosArm} (e : Loaded .macos l p s)
    (h : Active .macos p s n i k u)
    (start : u.pc = plus p.entry 44)
    (hi : i < 4) {fd : Word} (input : u.mem.read64 (p.slot i) = fd)
    (valid : fd.toNat < 2^31) :
    ∃ t, Segment (engine .macos p) p.ret u
      [cpu .macosArm p i 44 4 (.slot .read 0 8),
       cpu .macosArm p i 48 4 .none,
       bridge p ((image .macosArm).imports[0]!) 0 4 false,
       bridge p ((image .macosArm).imports[0]!) 4 4 true,
       bridge p ((image .macosArm).imports[0]!) 8 4 false] t ∧
      Calling .macos p u t (.close fd) none := by
  have g := e.geometry
  have broad := h.broad
  have read : u.mem.canRead (reg u 21) 8 = true := by
    rw [h.cursor];exact broad.readable _ _ (e.contextRead _ _ (slotRoom g hi))
  let b : Stub := ⟨0x10001c574,[0x70,0x00,0x00,0x90,0x10,0x2e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028058⟩
  have mem : b ∈ (image (profile .macos)).imports := .head _
  have destEq : plus p.entry 48+32612 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x1000145e0#64+l.slide)+48+32612 = 0x10001c574#64+l.slide
    bv_omega
  let t1 := opf94002a0 u
  have pc0 : u.pc = plus p.entry 44 := start
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 21) 0)) = ⟨plus p.entry 44,4,Operand.data .macosArm p i (.slot .read 0 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes] <;> exact h.cursor
  let t2 := op94001fd9 t1
  have pc1 : t1.pc = plus p.entry 48 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.bl 32612) = ⟨plus p.entry 48,4,Operand.data .macosArm p i .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have destPC : t2.pc = b.thunk+p.slide := by
    change t1.pc+32612 = _
    rw [pc1];exact destEq
  have resume : reg t2 30 = plus p.entry 52 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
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
      Quic.Winsock.ARM64.page _ _ (by decide) low]
    bv_omega
  let t3 := op90000070 t2
  have slotAddr : reg t3 16 + 88 = b.slot+p.slide := by
    change (t2.pc &&& 0xfffffffffffff000#64)+49152+88 = _
    rw [destPC];exact page
  have grant : t3.mem.canRead (reg t3 16 + 88) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 0 (by decide)).1
  let t4 := opf9402e10 t3
  let t5 := opd61f0200 t4
  have api : t5.pc = p.closeAPI := by
    change u.mem.read64 (reg t3 16 + 88) = _
    rw [slotAddr];exact e.slotValue (t := u) broad 0 (by decide)
  have loc0 : t2.pc = plus (b.thunk+p.slide) 0 := by
    change t2.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t2 (.adr true (.gpr 16) 49152) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t3.pc = plus (b.thunk+p.slide) 4 := by
    change t2.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t3 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 88)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t4.pc = plus (b.thunk+p.slide) 8 := by
    change t2.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t4 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  have arg : reg t5 0 = fd := by
    change u.mem.read64 (reg u 21) = _
    rw [h.cursor];exact input
  have gate : advance (profile .macos) p t5 = some (.native none (.close fd)) := by
    rw [← arg]
    exact closeGate (os := .macos) (by decide) h.live api
  have localPC : t5.pc ≠ p.ret := api.symm ▸ (g.external (by decide)).2
  refine ⟨t5,?_,?_⟩
  rotate_left
  · have aligned : t5.sp.toNat % 16 = 0 := by
      change u.sp.toNat % 16 = 0
      rw [h.sp];exact alignedFrame g
    refine ⟨localPC,gate,⟨h.live,h.sp,aligned,resume,⟨arg,valid⟩⟩,MemoryFrame.refl _ _,
      ?_,rfl,rfl⟩
    intro j lo hi
    have ne0 : j ≠ 0#5 := by intro eq;rw [eq] at lo hi;first | exact (by decide : ¬ 18 ≤ (0#5).toNat) lo | revert lo; decide | revert hi; decide
    have ne8 : j ≠ 8#5 := by intro eq;rw [eq] at lo hi;first | exact (by decide : ¬ 18 ≤ (0#5).toNat) lo | revert lo; decide | revert hi; decide
    have ne16 : j ≠ 16#5 := by intro eq;rw [eq] at lo hi;first | exact (by decide : ¬ 18 ≤ (0#5).toNat) lo | revert lo; decide | revert hi; decide
    have ne30 : j ≠ 30#5 := by intro eq;rw [eq] at lo hi;first | exact (by decide : ¬ 18 ≤ (0#5).toNat) lo | revert lo; decide | revert hi; decide
    simp [reg,RegFile.write,RegFile.read,t5,t4,t3,t2,t1,opf94002a0,op94001fd9,op90000070,opf9402e10,opd61f0200,ne0,ne8,ne16,ne30]
  refine congrStep (bodyStep (t := u) e broad ⟨11,by decide⟩
    (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 21) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [opf94002a0_eq _ u read]
  refine congrStep (bodyStep (t := t1) e broad ⟨12,by decide⟩
    (.bl 32612) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
  rw [op94001fd9_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 49152) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [op90000070_eq _ t2]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 88)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9402e10_eq _ t3 grant]
  refine congrStep (bridgeStep (t := t4) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t4]
  exact .nil _

theorem prepare_windows {l : Load .windowsArm} (e : Loaded .windows l p s)
    (h : Active .windows p s n i k u)
    (start : u.pc = plus p.entry 44)
    (hi : i < 4) {fd : Word} (input : u.mem.read64 (p.slot i) = fd)
    (valid : fd ≠ -1) :
    ∃ t, Segment (engine .windows p) p.ret u
      [cpu .windowsArm p i 44 4 (.slot .read 0 8),
       cpu .windowsArm p i 48 4 .none,
       bridge p ((image .windowsArm).imports[0]!) 0 4 false,
       bridge p ((image .windowsArm).imports[0]!) 4 4 true,
       bridge p ((image .windowsArm).imports[0]!) 8 4 false] t ∧
      Calling .windows p u t (.close fd) none := by
  have g := e.geometry
  have broad := h.broad
  have read : u.mem.canRead (reg u 21) 8 = true := by
    rw [h.cursor];exact broad.readable _ _ (e.contextRead _ _ (slotRoom g hi))
  let b : Stub := ⟨0x14001dd1c,[0x10,0x00,0x00,0xb0,0x10,0x0e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec18⟩
  have mem : b ∈ (image (profile .windows)).imports := .head _
  have destEq : plus p.entry 48+2556 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001d2f0#64+l.slide)+48+2556 = 0x14001dd1c#64+l.slide
    bv_omega
  let t1 := opf94002a0 u
  have pc0 : u.pc = plus p.entry 44 := start
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 21) 0)) = ⟨plus p.entry 44,4,Operand.data .windowsArm p i (.slot .read 0 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes] <;> exact h.cursor
  let t2 := op9400027f t1
  have pc1 : t1.pc = plus p.entry 48 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.bl 2556) = ⟨plus p.entry 48,4,Operand.data .windowsArm p i .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have destPC : t2.pc = b.thunk+p.slide := by
    change t1.pc+2556 = _
    rw [pc1];exact destEq
  have resume : reg t2 30 = plus p.entry 52 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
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
      Quic.Winsock.ARM64.page _ _ (by decide) low]
    bv_omega
  let t3 := opb0000010 t2
  have slotAddr : reg t3 16 + 3096 = b.slot+p.slide := by
    change (t2.pc &&& 0xfffffffffffff000#64)+4096+3096 = _
    rw [destPC];exact page
  have grant : t3.mem.canRead (reg t3 16 + 3096) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 0 (by decide)).1
  let t4 := opf9460e10 t3
  let t5 := opd61f0200 t4
  have api : t5.pc = p.closeAPI := by
    change u.mem.read64 (reg t3 16 + 3096) = _
    rw [slotAddr];exact e.slotValue (t := u) broad 0 (by decide)
  have loc0 : t2.pc = plus (b.thunk+p.slide) 0 := by
    change t2.pc = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer0 : observe t2 (.adr true (.gpr 16) 4096) =
      ⟨plus (b.thunk+p.slide) 0,4,[]⟩ := by
    simp [observe,loc0,State.readReg64,MemWidth.bytes]
  have loc1 : t3.pc = plus (b.thunk+p.slide) 4 := by
    change t2.pc+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer1 : observe t3 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3096)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t4.pc = plus (b.thunk+p.slide) 8 := by
    change t2.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t4 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  have arg : reg t5 0 = fd := by
    change u.mem.read64 (reg u 21) = _
    rw [h.cursor];exact input
  have gate : advance (profile .windows) p t5 = some (.native none (.close fd)) := by
    rw [← arg]
    exact closeGate (os := .windows) (by decide) h.live api
  have localPC : t5.pc ≠ p.ret := api.symm ▸ (g.external (by decide)).2
  refine ⟨t5,?_,?_⟩
  rotate_left
  · have aligned : t5.sp.toNat % 16 = 0 := by
      change u.sp.toNat % 16 = 0
      rw [h.sp];exact alignedFrame g
    refine ⟨localPC,gate,⟨h.live,h.sp,aligned,resume,⟨arg,valid⟩⟩,MemoryFrame.refl _ _,
      ?_,rfl,rfl⟩
    intro j lo hi
    have ne0 : j ≠ 0#5 := by intro eq;rw [eq] at lo hi;first | exact (by decide : ¬ 18 ≤ (0#5).toNat) lo | revert lo; decide | revert hi; decide
    have ne8 : j ≠ 8#5 := by intro eq;rw [eq] at lo hi;first | exact (by decide : ¬ 18 ≤ (0#5).toNat) lo | revert lo; decide | revert hi; decide
    have ne16 : j ≠ 16#5 := by intro eq;rw [eq] at lo hi;first | exact (by decide : ¬ 18 ≤ (0#5).toNat) lo | revert lo; decide | revert hi; decide
    have ne30 : j ≠ 30#5 := by intro eq;rw [eq] at lo hi;first | exact (by decide : ¬ 18 ≤ (0#5).toNat) lo | revert lo; decide | revert hi; decide
    simp [reg,RegFile.write,RegFile.read,t5,t4,t3,t2,t1,opf94002a0,op9400027f,opb0000010,opf9460e10,opd61f0200,ne0,ne8,ne16,ne30]
  refine congrStep (bodyStep (t := u) e broad ⟨11,by decide⟩
    (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 21) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [opf94002a0_eq _ u read]
  refine congrStep (bodyStep (t := t1) e broad ⟨12,by decide⟩
    (.bl 2556) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
  rw [op9400027f_eq _ t1]
  refine congrStep (bridgeStep (t := t2) e broad b mem ⟨0,by simp [words,b]⟩
    (.adr true (.gpr 16) 4096) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
  rw [opb0000010_eq _ t2]
  refine congrStep (bridgeStep (t := t3) e broad b mem ⟨1,by simp [words,b]⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3096)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
  rw [opf9460e10_eq _ t3 grant]
  refine congrStep (bridgeStep (t := t4) e broad b mem ⟨2,by simp [words,b]⟩
    (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
  rw [opd61f0200_eq _ t4]
  exact .nil _

theorem prepare_windows_cleanup {l : Load .windowsArm} (e : Loaded .windows l p s)
    (h : Active .windows p s n i k u)
    (start : u.pc = plus p.entry 56) :
    ∃ t, Segment (engine .windows p) p.ret u
      [cpu .windowsArm p i 56 4 .none,
       bridge p ((image .windowsArm).imports[1]!) 0 4 false,
       bridge p ((image .windowsArm).imports[1]!) 4 4 true,
       bridge p ((image .windowsArm).imports[1]!) 8 4 false] t ∧
      Calling .windows p u t .cleanup none := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x14001dd28,[0x10,0x00,0x00,0xb0,0x10,0xfa,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebf0⟩
  have mem : b ∈ (image (profile .windows)).imports := .tail _ (.head _)
  have destEq : plus p.entry 56+2560 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001d2f0#64+l.slide)+56+2560 = 0x14001dd28#64+l.slide
    bv_omega
  let t1 := op94000280 u
  have pc0 : u.pc = plus p.entry 56 := start
  have ev0 : observe u (.bl 2560) = ⟨plus p.entry 56,4,Operand.data .windowsArm p i .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+2560 = _
    rw [pc0];exact destEq
  have resume : reg t1 30 = plus p.entry 60 := by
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
      Quic.Winsock.ARM64.page _ _ (by decide) low]
    bv_omega
  let t2 := opb0000010 t1
  have slotAddr : reg t2 16 + 3056 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+4096+3056 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 3056) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 1 (by decide)).1
  let t3 := opf945fa10 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.cleanupAPI := by
    change u.mem.read64 (reg t2 16 + 3056) = _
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
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3056)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  have splitAPI := g.second (by decide)
  have gate := cleanupGate (s := t4) h.live splitAPI.2.2 api
  have localPC : t4.pc ≠ p.ret := api.symm ▸ splitAPI.2.1
  refine ⟨t4,?_,?_⟩
  rotate_left
  · have aligned : t4.sp.toNat % 16 = 0 := by
      change u.sp.toNat % 16 = 0
      rw [h.sp];exact alignedFrame g
    refine ⟨localPC,gate,⟨h.live,h.sp,aligned,resume,rfl⟩,MemoryFrame.refl _ _,
      ?_,rfl,rfl⟩
    intro j lo hi
    have ne0 : j ≠ 0#5 := by intro eq;rw [eq] at lo hi;first | exact (by decide : ¬ 18 ≤ (0#5).toNat) lo | revert lo; decide | revert hi; decide
    have ne8 : j ≠ 8#5 := by intro eq;rw [eq] at lo hi;first | exact (by decide : ¬ 18 ≤ (0#5).toNat) lo | revert lo; decide | revert hi; decide
    have ne16 : j ≠ 16#5 := by intro eq;rw [eq] at lo hi;first | exact (by decide : ¬ 18 ≤ (0#5).toNat) lo | revert lo; decide | revert hi; decide
    have ne30 : j ≠ 30#5 := by intro eq;rw [eq] at lo hi;first | exact (by decide : ¬ 18 ≤ (0#5).toNat) lo | revert lo; decide | revert hi; decide
    simp [reg,RegFile.write,RegFile.read,t4,t3,t2,t1,op94000280,opb0000010,opf945fa10,opd61f0200,ne0,ne8,ne16,ne30]
  refine congrStep (bodyStep (t := u) e broad ⟨14,by decide⟩
    (.bl 2560) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op94000280_eq _ u]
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


end Quic.ShellClose.ARM64
