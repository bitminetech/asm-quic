import Proofs.QuicPeerIDOkARM64Transfer
namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}


open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)
open Quic.MessageHash.ARM64 (writable)
variable {i j k n : Nat} {m l : Memory} {q : Bool} {v : State} {x : Address}

set_option linter.unusedSimpArgs false


local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,Quic.HeapFree.ARM64.reg,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))


def op97 (s : State) : State :=
  {s with sp := s.sp+144, regs := (s.regs.write 29 (s.mem.read64 (s.sp))).write 30 (s.mem.read64 (s.sp+8)), pc := s.pc+4}

theorem op97_eq (pr : Program) (s : State)
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp) 8 = true)
    (h2 : s.mem.canRead (s.sp+8) 8 = true) :
    pr.evalInst (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 144)) s = op97 s := by
  try simp [reg,Quic.HeapFree.ARM64.reg,State.readReg64,BitVec.sub_eq_add_neg] at h0 h1 h2
  evaluateScalar op97
  all_goals try rfl

structure Written (base : Address) (s t : State) : Prop where
  pc : t.pc = base+368
  live : t.status = .Running
  sp : t.sp = stack s
  stable : Stable s t.mem

theorem savedWord (e : Entry base delta s) (h : Written base s t) {k : Nat} (fit : k < 12) :
    t.mem.read64 (slot (stack s) k) = (saves s 6).read64 (slot (stack s) k) := by
  apply read64_agrees
  intro i hi
  change t.mem.cells (offset (stack s) (8*k) + BitVec.ofNat 64 i) = (saves s 6).cells (offset (stack s) (8*k) + BitVec.ofNat 64 i)
  rw [show offset (stack s) (8*k) + BitVec.ofNat 64 i = offset (stack s) (8*k+i) from plus _ _ _]
  refine h.stable.frame _ (.inr ?_)
  rw [slotNat e (by omega)]
  have := e.room;omega

theorem savedPairRead (e : Entry base delta s) (h : Written base s t) (k : Nat) (fit : k < 6) :
    t.mem.read64 (slot (stack s) (2*k)) = s.readReg64 (saveOrder k).1 ∧
    t.mem.read64 (slot (stack s) (2*k+1)) = s.readReg64 (saveOrder k).2 := by
  rw [savedWord e h (by omega),savedWord e h (by omega)]
  rw [savedEq s 6 (by decide)]
  exact saved_pair _ _ 6 (by decide) fit

def restoreLog (base a : Address) : List Event :=
  [⟨base+368,4,[(.read,a+80,16)]⟩,
   ⟨base+372,4,[(.read,a+64,16)]⟩,
   ⟨base+376,4,[(.read,a+48,16)]⟩,
   ⟨base+380,4,[(.read,a+32,16)]⟩,
   ⟨base+384,4,[(.read,a+16,16)]⟩,
   ⟨base+388,4,[(.read,a,16)]⟩,⟨base+392,4,[]⟩]

theorem restorePath (e : Entry base delta s) (h : Written base s t) :
    ∃ v, Path base delta t (restoreLog base (stack s)) v ∧ v.mem = t.mem ∧ v.sp = s.sp ∧
      v.pc = reg s 30 ∧ v.status = .Running ∧ reg v 0 = reg t 0 ∧
      (∀ r : Fin 11, reg v (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) := by
  have code := h.stable.code e
  have aligned : t.spAligned = true := by
    exact stackAlign e h.sp
  have read (n : Nat) (hn : n < 12) : t.mem.canRead (slot (stack s) n) 8 = true :=
    by
      have addr : slot (stack s) n = loc s (208+8*n) := by
        change offset (stack s) (8*n) = _
        simp only [loc,buf,stack,offset,BitVec.ofNat_add,← BitVec.add_assoc]
        rw [show s.sp-352+BitVec.ofNat 64 208 = s.sp-144 by bv_omega]
      rw [addr];exact h.stable.read e (by omega)
  let v43 := t
  have pc43 : v43.pc = base+368 := h.pc
  have l43 : t.mem.canRead (t.sp+80) 8 = true := by
    rw [h.sp]
    exact read 10 (by decide)
  have r43 : t.mem.canRead (t.sp+80+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact read 11 (by decide)
  have p43 := one (s:=v43) (k:=92) code (by decide) pc43 h.live (dec92 e)
    (Quic.MessageHash.ARM64.op43_eq _ _ aligned l43 r43)
  let v44 := Quic.MessageHash.ARM64.op43 v43
  change Path base delta v43 [⟨base+368,4,[(.read,t.sp+80,16)]⟩] v44 at p43
  rw [h.sp] at p43
  have pc44 : v44.pc = base+372 := by
    change v43.pc+4 = _
    rw [pc43,BitVec.add_assoc];rfl
  have left27 : t.mem.read64 (t.sp+80) = reg s 27 := by
    rw [h.sp]
    exact (savedPairRead e h 5 (by decide)).1
  have right28 : t.mem.read64 (t.sp+80+8) = reg s 28 := by
    rw [h.sp,BitVec.add_assoc]
    exact (savedPairRead e h 5 (by decide)).2
  have l44 : t.mem.canRead (t.sp+64) 8 = true := by
    rw [h.sp]
    exact read 8 (by decide)
  have r44 : t.mem.canRead (t.sp+64+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact read 9 (by decide)
  have p44 := one (s:=v44) (k:=93) code (by decide) pc44 h.live (dec93 e)
    (Quic.MessageHash.ARM64.op44_eq _ _ aligned l44 r44)
  let v45 := Quic.MessageHash.ARM64.op44 v44
  change Path base delta v44 [⟨base+372,4,[(.read,t.sp+64,16)]⟩] v45 at p44
  rw [h.sp] at p44
  have pc45 : v45.pc = base+376 := by
    change v44.pc+4 = _
    rw [pc44,BitVec.add_assoc];rfl
  have left25 : t.mem.read64 (t.sp+64) = reg s 25 := by
    rw [h.sp]
    exact (savedPairRead e h 4 (by decide)).1
  have right26 : t.mem.read64 (t.sp+64+8) = reg s 26 := by
    rw [h.sp,BitVec.add_assoc]
    exact (savedPairRead e h 4 (by decide)).2
  have l45 : t.mem.canRead (t.sp+48) 8 = true := by
    rw [h.sp]
    exact read 6 (by decide)
  have r45 : t.mem.canRead (t.sp+48+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact read 7 (by decide)
  have p45 := one (s:=v45) (k:=94) code (by decide) pc45 h.live (dec94 e)
    (Quic.MessageHash.ARM64.op45_eq _ _ aligned l45 r45)
  let v46 := Quic.MessageHash.ARM64.op45 v45
  change Path base delta v45 [⟨base+376,4,[(.read,t.sp+48,16)]⟩] v46 at p45
  rw [h.sp] at p45
  have pc46 : v46.pc = base+380 := by
    change v45.pc+4 = _
    rw [pc45,BitVec.add_assoc];rfl
  have left23 : t.mem.read64 (t.sp+48) = reg s 23 := by
    rw [h.sp]
    exact (savedPairRead e h 3 (by decide)).1
  have right24 : t.mem.read64 (t.sp+48+8) = reg s 24 := by
    rw [h.sp,BitVec.add_assoc]
    exact (savedPairRead e h 3 (by decide)).2
  have l46 : t.mem.canRead (t.sp+32) 8 = true := by
    rw [h.sp]
    exact read 4 (by decide)
  have r46 : t.mem.canRead (t.sp+32+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact read 5 (by decide)
  have p46 := one (s:=v46) (k:=95) code (by decide) pc46 h.live (dec95 e)
    (Quic.MessageHash.ARM64.op46_eq _ _ aligned l46 r46)
  let v47 := Quic.MessageHash.ARM64.op46 v46
  change Path base delta v46 [⟨base+380,4,[(.read,t.sp+32,16)]⟩] v47 at p46
  rw [h.sp] at p46
  have pc47 : v47.pc = base+384 := by
    change v46.pc+4 = _
    rw [pc46,BitVec.add_assoc];rfl
  have left21 : t.mem.read64 (t.sp+32) = reg s 21 := by
    rw [h.sp]
    exact (savedPairRead e h 2 (by decide)).1
  have right22 : t.mem.read64 (t.sp+32+8) = reg s 22 := by
    rw [h.sp,BitVec.add_assoc]
    exact (savedPairRead e h 2 (by decide)).2
  have l47 : t.mem.canRead (t.sp+16) 8 = true := by
    rw [h.sp]
    exact read 2 (by decide)
  have r47 : t.mem.canRead (t.sp+16+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact read 3 (by decide)
  have p47 := one (s:=v47) (k:=96) code (by decide) pc47 h.live (dec96 e)
    (Quic.MessageHash.ARM64.op47_eq _ _ aligned l47 r47)
  let v48 := Quic.MessageHash.ARM64.op47 v47
  change Path base delta v47 [⟨base+384,4,[(.read,t.sp+16,16)]⟩] v48 at p47
  rw [h.sp] at p47
  have pc48 : v48.pc = base+388 := by
    change v47.pc+4 = _
    rw [pc47,BitVec.add_assoc];rfl
  have left19 : t.mem.read64 (t.sp+16) = reg s 19 := by
    rw [h.sp]
    exact (savedPairRead e h 1 (by decide)).1
  have right20 : t.mem.read64 (t.sp+16+8) = reg s 20 := by
    rw [h.sp,BitVec.add_assoc]
    exact (savedPairRead e h 1 (by decide)).2
  have l48 : t.mem.canRead (t.sp) 8 = true := by
    rw [h.sp]
    simpa [slot] using read 0 (by decide)
  have r48 : t.mem.canRead (t.sp+8) 8 = true := by
    rw [h.sp]
    exact read 1 (by decide)
  have p48 := one (s:=v48) (k:=97) code (by decide) pc48 h.live (dec97 e)
    (op97_eq _ _ aligned l48 r48)
  let v49 := op97 v48
  change Path base delta v48 [⟨base+388,4,[(.read,t.sp,16)]⟩] v49 at p48
  rw [h.sp] at p48
  have pc49 : v49.pc = base+392 := by
    change v48.pc+4 = _
    rw [pc48,BitVec.add_assoc];rfl
  have left29 : t.mem.read64 (t.sp) = reg s 29 := by
    rw [h.sp]
    have eq := (savedPairRead e h 0 (by decide)).1
    rw [show slot (stack s) (2*0) = stack s from BitVec.add_zero _] at eq
    exact eq
  have right30 : t.mem.read64 (t.sp+8) = reg s 30 := by
    rw [h.sp]
    exact (savedPairRead e h 0 (by decide)).2
  have p49 := one (s:=v49) (k:=98) code (by decide) pc49 h.live (dec98 e) (Quic.MessageHash.ARM64.op49_eq _ _)
  refine ⟨Quic.MessageHash.ARM64.op49 v49,p43.trans (p44.trans (p45.trans (p46.trans (p47.trans (p48.trans p49))))),
    rfl,?_,right30,h.live,rfl,?_⟩
  · change t.sp+144 = _
    rw [h.sp,stack,BitVec.sub_add_cancel]
  · intro r
    have cases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact left19
    · exact right20
    · exact left21
    · exact right22
    · exact left23
    · exact right24
    · exact left25
    · exact right26
    · exact left27
    · exact right28
    · exact left29

#print axioms restorePath
end Quic.PeerIDOk.ARM64
