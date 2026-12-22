import Proofs.QuicMessageHashARM64Commit
namespace Quic.MessageHash.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}


theorem savedWord (e : Entry base delta s) (h : Written base s t) {k : Nat} (fit : k < 12) :
    t.mem.read64 (slot (stack s) k) = (saves s 6).read64 (slot (stack s) k) := by
  apply read64_agrees
  intro i hi
  change t.mem.cells (offset (stack s) (8*k) + BitVec.ofNat 64 i) = (saves s 6).cells (offset (stack s) (8*k) + BitVec.ofNat 64 i)
  rw [addOffset]
  apply h.stable.frame
  have sep : other s (offset (stack s) (8*k+i)) := by
    unfold other
    rw [slotNat e (by omega)]
    have := e.separate
    have := e.room
    omega
  exact ⟨.inr ⟨8*k+i,by omega,by rw [Nat.zero_add]⟩,outsideRegion e sep (by decide),
    outsideRegion e sep (by decide)⟩

theorem savedPairRead (e : Entry base delta s) (h : Written base s t) (k : Nat) (fit : k < 6) :
    t.mem.read64 (slot (stack s) (2*k)) = s.readReg64 (saveOrder k).1 ∧
    t.mem.read64 (slot (stack s) (2*k+1)) = s.readReg64 (saveOrder k).2 := by
  rw [savedWord e h (by omega),savedWord e h (by omega)]
  exact saved_pair _ _ 6 (by decide) fit

def restoreLog (base a : Address) : List Event :=
  [⟨base+172,4,[(.read,a+80,16)]⟩,
   ⟨base+176,4,[(.read,a+64,16)]⟩,
   ⟨base+180,4,[(.read,a+48,16)]⟩,
   ⟨base+184,4,[(.read,a+32,16)]⟩,
   ⟨base+188,4,[(.read,a+16,16)]⟩,
   ⟨base+192,4,[(.read,a,16)]⟩,⟨base+196,4,[]⟩]

theorem restorePath (e : Entry base delta s) (h : Written base s t) :
    ∃ v, Path base t (restoreLog base (stack s)) v ∧ v.mem = t.mem ∧ v.sp = s.sp ∧
      v.pc = reg s 30 ∧ v.status = .Running ∧
      (∀ r : Fin 11, reg v (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) := by
  have code := h.stable.code e
  have aligned : t.spAligned = true := by
    simpa [State.spAligned,h.sp,seed] using e.hash.aligned
  have read (n : Nat) (hn : n < 12) : t.mem.canRead (slot (stack s) n) 8 = true :=
    h.stable.keep.readable _ _ (e.readStack n (by omega))
  let v43 := t
  have pc43 : v43.pc = base+172 := h.pc
  have l43 : t.mem.canRead (t.sp+80) 8 = true := by
    rw [h.sp]
    exact read 10 (by decide)
  have r43 : t.mem.canRead (t.sp+80+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact read 11 (by decide)
  have p43 := one (s:=v43) (k:=43) code (by decide) pc43 h.live dec43
    (op43_eq _ _ aligned l43 r43)
  let v44 := op43 v43
  change Path base v43 [⟨base+172,4,[(.read,t.sp+80,16)]⟩] v44 at p43
  rw [h.sp] at p43
  have pc44 : v44.pc = base+176 := by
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
  have p44 := one (s:=v44) (k:=44) code (by decide) pc44 h.live dec44
    (op44_eq _ _ aligned l44 r44)
  let v45 := op44 v44
  change Path base v44 [⟨base+176,4,[(.read,t.sp+64,16)]⟩] v45 at p44
  rw [h.sp] at p44
  have pc45 : v45.pc = base+180 := by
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
  have p45 := one (s:=v45) (k:=45) code (by decide) pc45 h.live dec45
    (op45_eq _ _ aligned l45 r45)
  let v46 := op45 v45
  change Path base v45 [⟨base+180,4,[(.read,t.sp+48,16)]⟩] v46 at p45
  rw [h.sp] at p45
  have pc46 : v46.pc = base+184 := by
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
  have p46 := one (s:=v46) (k:=46) code (by decide) pc46 h.live dec46
    (op46_eq _ _ aligned l46 r46)
  let v47 := op46 v46
  change Path base v46 [⟨base+184,4,[(.read,t.sp+32,16)]⟩] v47 at p46
  rw [h.sp] at p46
  have pc47 : v47.pc = base+188 := by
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
  have p47 := one (s:=v47) (k:=47) code (by decide) pc47 h.live dec47
    (op47_eq _ _ aligned l47 r47)
  let v48 := op47 v47
  change Path base v47 [⟨base+188,4,[(.read,t.sp+16,16)]⟩] v48 at p47
  rw [h.sp] at p47
  have pc48 : v48.pc = base+192 := by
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
  have p48 := one (s:=v48) (k:=48) code (by decide) pc48 h.live dec48
    (op48_eq _ _ aligned l48 r48)
  let v49 := op48 v48
  change Path base v48 [⟨base+192,4,[(.read,t.sp,16)]⟩] v49 at p48
  rw [h.sp] at p48
  have pc49 : v49.pc = base+196 := by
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
  have p49 := one (s:=v49) (k:=49) code (by decide) pc49 h.live dec49 (op49_eq _ _)
  refine ⟨op49 v49,p43.trans (p44.trans (p45.trans (p46.trans (p47.trans (p48.trans p49))))),
    rfl,?_,right30,h.live,?_⟩
  · change t.sp+112 = _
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
end Quic.MessageHash.ARM64
