import Proofs.QuicShellReceiveARM64Kernel
import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive.ARM64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

theorem page (x d : Address) (sm : d &&& 4095#64 = d)
    (al : x.toNat % 4096 = 0) : (x+d) &&& 0xfffffffffffff000#64 = x := by
  have low : x &&& 4095#64 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change x.toNat &&& (2^12-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod];exact al
  have hi : x &&& ~~~4095#64 = x := by
    have h := @BitVec.and_or_distrib_left 64 x 4095#64 (~~~4095#64)
    rw [BitVec.or_not_self,BitVec.and_allOnes,low] at h
    simp at h
    exact h.symm
  have sep : x &&& d = 0 := by
    rw [← sm,BitVec.and_comm d,← BitVec.and_assoc,low];simp
  have clear : d &&& ~~~4095#64 = 0 := by
    rw [← sm,BitVec.and_assoc,BitVec.and_not_self];simp
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ sep,BitVec.and_comm,BitVec.and_or_distrib_left,
    BitVec.and_comm _ x,BitVec.and_comm _ d]
  change x &&& ~~~4095#64 ||| d &&& ~~~4095#64 = x
  rw [hi,clear];simp


theorem provider_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s)
    (h : Prepared .macos p s w past i off fd 132 .first (.recvfrom k off (ShellReceive.request .macos fd)) u) :
    let q := Query.recvfrom k off (ShellReceive.request .macos fd)
    Block (model .macos) p u env q (providerPlan p q .macosArm) (Responded .macos p s w past i off fd (env k)) := by
  intro q cs ys post finish
  have g := e.geometry
  have broad := h.broad
  have atPC := h.pc
  let b : Stub := ⟨0x10001c5a4,[0x70,0x00,0x00,0x90,0x10,0x3e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028078⟩
  have mem : b ∈ (image .receive (profile .macos)).imports := .head _
  have destEq : plus p.entry 132+33152 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x1000143a0#64+l.slide)+132+33152 = 0x10001c5a4#64+l.slide
    bv_omega
  let t1 := op94002060 u
  have pc0 : u.pc = plus p.entry 132 := atPC
  have ev0 : observe u (.bl 33152) = ⟨plus p.entry 132,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+33152 = _
    rw [pc0];exact destEq
  have resume : reg t1 30 = plus p.entry 136 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+49152+120 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 16384 = 0 := l.pageSlide
    have low : (0x10001c000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (4295081984+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x10001c5a4#64+l.slide) &&& _) + _ + _ = 0x100028078#64+l.slide
    rw [show 0x10001c5a4#64+l.slide = (0x10001c000#64+l.slide)+1444 by bv_omega,
      page _ _ (by decide) low]
    bv_omega
  let t2 := op90000070 t1
  have slotAddr : reg t2 16 + 120 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+49152+120 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 120) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 0 (by decide)).1
  let t3 := opf9403e10 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 0 := by
    change u.mem.read64 (reg t2 16 + 120) = _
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
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 120)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  have gate : (engine .macos p env).step t4 = some (.native none .first) := by
    have live : t4.status = .Running := h.live
    change advance .receive .macosArm p t4 = _
    simp [advance,live,api,platform]
  have early : (engine .macos p env).pc t4 ≠ some p.ret :=
    fun eq => (g.external (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .macos p t4 .first q := by
    have gr := grants e (u := u) h.broad h.params
    exact ⟨h.live,h.sp,alignedFrame (os := .macos) g,resume,gr.1,gr.2.1,gr.2.2.1,gr.2.2.2,h.params⟩
  have call : Calling .macos p s w past i off fd .first q t4 :=
    ⟨ready,h.broad,h.stored,h.ctx,h.list,h.index,h.log,h.hit,h.handle,h.ptr,h.room,h.x18,h.vec,h.tp⟩
  have path : Segment (engine .macos p env) p.ret u
      [cpu .receive .macosArm p 132 4 .none,bridge p ⟨0x10001c5a4,[0x70,0x00,0x00,0x90,0x10,0x3e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028078⟩ 0 4 false,bridge p ⟨0x10001c5a4,[0x70,0x00,0x00,0x90,0x10,0x3e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028078⟩ 4 4 true,bridge p ⟨0x10001c5a4,[0x70,0x00,0x00,0x90,0x10,0x3e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028078⟩ 8 4 false] t4 := by
    refine congrStep (bodyStep (t := u) e broad ⟨33,by decide⟩
      (.bl 33152) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op94002060_eq _ u]
    refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
      (.adr true (.gpr 16) 49152) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
    rw [op90000070_eq _ t1]
    refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
      (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 120)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
    rw [opf9403e10_eq _ t2 grant]
    refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
      (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
    rw [opd61f0200_eq _ t3]
    exact .nil _
  apply path.thenRun (ys := .native none .first q :: ys)
  refine Executes.invoke early gate ready (possible (os := .macos) g h.room t4 k fd) ?_
  exact fun t rep => finish t (Calling.after g call (by decide) rep)

theorem provider_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s)
    (h : Prepared .windows p s w past i off fd 132 .first (.recvfrom k off (ShellReceive.request .windows fd)) u) :
    let q := Query.recvfrom k off (ShellReceive.request .windows fd)
    Block (model .windows) p u env q (providerPlan p q .windowsArm) (Responded .windows p s w past i off fd (env k)) := by
  intro q cs ys post finish
  have g := e.geometry
  have broad := h.broad
  have atPC := h.pc
  let b : Stub := ⟨0x14001dd40,[0x10,0x00,0x00,0xb0,0x10,0x1a,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec30⟩
  have mem : b ∈ (image .receive (profile .windows)).imports := .head _
  have destEq : plus p.entry 132+3132 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001d080#64+l.slide)+132+3132 = 0x14001dd40#64+l.slide
    bv_omega
  let t1 := op9400030f u
  have pc0 : u.pc = plus p.entry 132 := atPC
  have ev0 : observe u (.bl 3132) = ⟨plus p.entry 132,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have destPC : t1.pc = b.thunk+p.slide := by
    change u.pc+3132 = _
    rw [pc0];exact destEq
  have resume : reg t1 30 = plus p.entry 136 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have page : ((b.thunk+p.slide) &&& 0xfffffffffffff000#64)+4096+3120 =
      b.slot+p.slide := by
    have al : l.slide.toNat % 4096 = 0 := l.pageSlide
    have low : (0x14001d000#64 + l.slide).toNat % 4096 = 0 := by
      rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2^64)]
      change (5368827904+l.slide.toNat)%4096 = 0
      omega
    rw [e.linked.slide]
    change ((0x14001dd40#64+l.slide) &&& _) + _ + _ = 0x14001ec30#64+l.slide
    rw [show 0x14001dd40#64+l.slide = (0x14001d000#64+l.slide)+3392 by bv_omega,
      page _ _ (by decide) low]
    bv_omega
  let t2 := opb0000010 t1
  have slotAddr : reg t2 16 + 3120 = b.slot+p.slide := by
    change (t1.pc &&& 0xfffffffffffff000#64)+4096+3120 = _
    rw [destPC];exact page
  have grant : t2.mem.canRead (reg t2 16 + 3120) 8 = true := by
    rw [slotAddr];exact broad.readable _ _ (e.slots 0 (by decide)).1
  let t3 := opf9461a10 t2
  let t4 := opd61f0200 t3
  have api : t4.pc = p.api 0 := by
    change u.mem.read64 (reg t2 16 + 3120) = _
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
  have veneer1 : observe t2 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3120)) =
      ⟨plus (b.thunk+p.slide) 4,4,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,loc1,State.readReg64,MemWidth.bytes] <;> exact slotAddr
  have loc2 : t3.pc = plus (b.thunk+p.slide) 8 := by
    change t1.pc+4+4 = _
    rw [destPC];simp [plus,BitVec.add_assoc]
  have veneer2 : observe t3 (.br (.gpr 16)) =
      ⟨plus (b.thunk+p.slide) 8,4,[]⟩ := by
    simp [observe,loc2,State.readReg64,MemWidth.bytes]
  have gate : (engine .windows p env).step t4 = some (.native none .first) := by
    have live : t4.status = .Running := h.live
    change advance .receive .windowsArm p t4 = _
    simp [advance,live,api,platform]
  have early : (engine .windows p env).pc t4 ≠ some p.ret :=
    fun eq => (g.external (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .windows p t4 .first q := by
    have gr := grants e (u := u) h.broad h.params
    exact ⟨h.live,h.sp,alignedFrame (os := .windows) g,resume,gr.1,gr.2.1,gr.2.2.1,gr.2.2.2,h.params⟩
  have call : Calling .windows p s w past i off fd .first q t4 :=
    ⟨ready,h.broad,h.stored,h.ctx,h.list,h.index,h.log,h.hit,h.handle,h.ptr,h.room,h.x18,h.vec,h.tp⟩
  have path : Segment (engine .windows p env) p.ret u
      [cpu .receive .windowsArm p 132 4 .none,bridge p ⟨0x14001dd40,[0x10,0x00,0x00,0xb0,0x10,0x1a,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec30⟩ 0 4 false,bridge p ⟨0x14001dd40,[0x10,0x00,0x00,0xb0,0x10,0x1a,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec30⟩ 4 4 true,bridge p ⟨0x14001dd40,[0x10,0x00,0x00,0xb0,0x10,0x1a,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec30⟩ 8 4 false] t4 := by
    refine congrStep (bodyStep (t := u) e broad ⟨33,by decide⟩
      (.bl 3132) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op9400030f_eq _ u]
    refine congrStep (bridgeStep (t := t1) e broad b mem ⟨0,by simp [words,b]⟩
      (.adr true (.gpr 16) 4096) (by unfold b; rfl) loc0 h.live (by intro h;cases h) ?_) veneer0
    rw [opb0000010_eq _ t1]
    refine congrStep (bridgeStep (t := t2) e broad b mem ⟨1,by simp [words,b]⟩
      (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3120)) (by unfold b; rfl) loc1 h.live (by intro h;cases h) ?_) veneer1
    rw [opf9461a10_eq _ t2 grant]
    refine congrStep (bridgeStep (t := t3) e broad b mem ⟨2,by simp [words,b]⟩
      (.br (.gpr 16)) (by unfold b; rfl) loc2 h.live (by intro h;cases h) ?_) veneer2
    rw [opd61f0200_eq _ t3]
    exact .nil _
  apply path.thenRun (ys := .native none .first q :: ys)
  refine Executes.invoke early gate ready (possible (os := .windows) g h.room t4 k fd) ?_
  exact fun t rep => finish t (Calling.after g call (by decide) rep)

end Quic.ShellUDP.Receive.ARM64.ReceiveProof
