import Proofs.QuicDeriveKeysARM64Keep
namespace Quic.DeriveKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset region addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {base delta a p : Address} {s t u : State} {os : OS}

structure Written (base : Address) (s t : State) : Prop where
  pc : t.pc = base+136
  sp : t.sp = stack s
  live : t.status = .Running
  keep : Retained s.mem t.mem
  code : HasImage base t.mem
  slots : ∀ i < 96, t.mem.cells (offset (stack s) i) = (saves s 6).cells (offset (stack s) i)

theorem savedWord (_e : Entry base s) (h : Written base s t) {k : Nat} (fit : k < 12) :
    t.mem.read64 (slot (stack s) k) = (saves s 6).read64 (slot (stack s) k) := by
  apply read64_agrees
  intro i hi
  change t.mem.cells (offset (stack s) (8*k) + BitVec.ofNat 64 i) = (saves s 6).cells (offset (stack s) (8*k) + BitVec.ofNat 64 i)
  rw [addOffset]
  exact h.slots _ (by omega)

theorem savedPairRead (e : Entry base s) (h : Written base s t) (k : Nat) (fit : k < 6) :
    t.mem.read64 (slot (stack s) (2*k)) = s.readReg64 (saveOrder k).1 ∧
    t.mem.read64 (slot (stack s) (2*k+1)) = s.readReg64 (saveOrder k).2 := by
  rw [savedWord e h (by omega),savedWord e h (by omega)]
  exact saved_pair _ _ 6 (by decide) fit

def restoreLog (base a : Address) : List Event :=
  [⟨base+136,4,[(.read,a+80,16)]⟩,
   ⟨base+140,4,[(.read,a+64,16)]⟩,
   ⟨base+144,4,[(.read,a+48,16)]⟩,
   ⟨base+148,4,[(.read,a+32,16)]⟩,
   ⟨base+152,4,[(.read,a+16,16)]⟩,
   ⟨base+156,4,[(.read,a,16)]⟩,⟨base+160,4,[]⟩]

theorem restorePath (e : Entry base s) (h : Written base s t) :
    ∃ v, Path base t (restoreLog base (stack s)) v ∧ v.mem = t.mem ∧ v.sp = s.sp ∧
      v.pc = reg s 30 ∧ v.status = .Running ∧ reg v 0 = reg t 0 ∧
      (∀ r : Fin 11, reg v (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) := by
  have code := h.code
  have aligned : t.spAligned = true := by
    simpa [State.spAligned,h.sp] using e.innerAligned
  have read (n : Nat) (hn : n < 12) : t.mem.canRead (slot (stack s) n) 8 = true :=
    h.keep.readable _ _ (e.readStack n (by omega))
  let v34 := t
  have pc34 : v34.pc = base+136 := h.pc
  have l34 : t.mem.canRead (t.sp+80) 8 = true := by
    rw [h.sp]
    exact read 10 (by decide)
  have r34 : t.mem.canRead (t.sp+80+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact read 11 (by decide)
  have p34 := one (s:=v34) (k:=34) code (by decide) pc34 h.live dec34
    (op34_eq _ _ aligned l34 r34)
  let v35 := op34 v34
  change Path base v34 [⟨base+136,4,[(.read,t.sp+80,16)]⟩] v35 at p34
  rw [h.sp] at p34
  have pc35 : v35.pc = base+140 := by
    change v34.pc+4 = _
    rw [pc34,BitVec.add_assoc];rfl
  have left27 : t.mem.read64 (t.sp+80) = reg s 27 := by
    rw [h.sp]
    exact (savedPairRead e h 5 (by decide)).1
  have right28 : t.mem.read64 (t.sp+80+8) = reg s 28 := by
    rw [h.sp,BitVec.add_assoc]
    exact (savedPairRead e h 5 (by decide)).2
  have l35 : t.mem.canRead (t.sp+64) 8 = true := by
    rw [h.sp]
    exact read 8 (by decide)
  have r35 : t.mem.canRead (t.sp+64+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact read 9 (by decide)
  have p35 := one (s:=v35) (k:=35) code (by decide) pc35 h.live dec35
    (op35_eq _ _ aligned l35 r35)
  let v36 := op35 v35
  change Path base v35 [⟨base+140,4,[(.read,t.sp+64,16)]⟩] v36 at p35
  rw [h.sp] at p35
  have pc36 : v36.pc = base+144 := by
    change v35.pc+4 = _
    rw [pc35,BitVec.add_assoc];rfl
  have left25 : t.mem.read64 (t.sp+64) = reg s 25 := by
    rw [h.sp]
    exact (savedPairRead e h 4 (by decide)).1
  have right26 : t.mem.read64 (t.sp+64+8) = reg s 26 := by
    rw [h.sp,BitVec.add_assoc]
    exact (savedPairRead e h 4 (by decide)).2
  have l36 : t.mem.canRead (t.sp+48) 8 = true := by
    rw [h.sp]
    exact read 6 (by decide)
  have r36 : t.mem.canRead (t.sp+48+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact read 7 (by decide)
  have p36 := one (s:=v36) (k:=36) code (by decide) pc36 h.live dec36
    (op36_eq _ _ aligned l36 r36)
  let v37 := op36 v36
  change Path base v36 [⟨base+144,4,[(.read,t.sp+48,16)]⟩] v37 at p36
  rw [h.sp] at p36
  have pc37 : v37.pc = base+148 := by
    change v36.pc+4 = _
    rw [pc36,BitVec.add_assoc];rfl
  have left23 : t.mem.read64 (t.sp+48) = reg s 23 := by
    rw [h.sp]
    exact (savedPairRead e h 3 (by decide)).1
  have right24 : t.mem.read64 (t.sp+48+8) = reg s 24 := by
    rw [h.sp,BitVec.add_assoc]
    exact (savedPairRead e h 3 (by decide)).2
  have l37 : t.mem.canRead (t.sp+32) 8 = true := by
    rw [h.sp]
    exact read 4 (by decide)
  have r37 : t.mem.canRead (t.sp+32+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact read 5 (by decide)
  have p37 := one (s:=v37) (k:=37) code (by decide) pc37 h.live dec37
    (op37_eq _ _ aligned l37 r37)
  let v38 := op37 v37
  change Path base v37 [⟨base+148,4,[(.read,t.sp+32,16)]⟩] v38 at p37
  rw [h.sp] at p37
  have pc38 : v38.pc = base+152 := by
    change v37.pc+4 = _
    rw [pc37,BitVec.add_assoc];rfl
  have left21 : t.mem.read64 (t.sp+32) = reg s 21 := by
    rw [h.sp]
    exact (savedPairRead e h 2 (by decide)).1
  have right22 : t.mem.read64 (t.sp+32+8) = reg s 22 := by
    rw [h.sp,BitVec.add_assoc]
    exact (savedPairRead e h 2 (by decide)).2
  have l38 : t.mem.canRead (t.sp+16) 8 = true := by
    rw [h.sp]
    exact read 2 (by decide)
  have r38 : t.mem.canRead (t.sp+16+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact read 3 (by decide)
  have p38 := one (s:=v38) (k:=38) code (by decide) pc38 h.live dec38
    (op38_eq _ _ aligned l38 r38)
  let v39 := op38 v38
  change Path base v38 [⟨base+152,4,[(.read,t.sp+16,16)]⟩] v39 at p38
  rw [h.sp] at p38
  have pc39 : v39.pc = base+156 := by
    change v38.pc+4 = _
    rw [pc38,BitVec.add_assoc];rfl
  have left19 : t.mem.read64 (t.sp+16) = reg s 19 := by
    rw [h.sp]
    exact (savedPairRead e h 1 (by decide)).1
  have right20 : t.mem.read64 (t.sp+16+8) = reg s 20 := by
    rw [h.sp,BitVec.add_assoc]
    exact (savedPairRead e h 1 (by decide)).2
  have l39 : t.mem.canRead (t.sp) 8 = true := by
    rw [h.sp]
    simpa [slot] using read 0 (by decide)
  have r39 : t.mem.canRead (t.sp+8) 8 = true := by
    rw [h.sp]
    exact read 1 (by decide)
  have p39 := one (s:=v39) (k:=39) code (by decide) pc39 h.live dec39
    (op39_eq _ _ aligned l39 r39)
  let v40 := op39 v39
  change Path base v39 [⟨base+156,4,[(.read,t.sp,16)]⟩] v40 at p39
  rw [h.sp] at p39
  have pc40 : v40.pc = base+160 := by
    change v39.pc+4 = _
    rw [pc39,BitVec.add_assoc];rfl
  have left29 : t.mem.read64 (t.sp) = reg s 29 := by
    rw [h.sp]
    have eq := (savedPairRead e h 0 (by decide)).1
    rw [show slot (stack s) (2*0) = stack s from BitVec.add_zero _] at eq
    exact eq
  have right30 : t.mem.read64 (t.sp+8) = reg s 30 := by
    rw [h.sp]
    exact (savedPairRead e h 0 (by decide)).2
  have p40 := one (s:=v40) (k:=40) code (by decide) pc40 h.live dec40 (op40_eq _ _)
  refine ⟨op40 v40,p34.trans (p35.trans (p36.trans (p37.trans (p38.trans (p39.trans p40))))),
    rfl,?_,right30,h.live,rfl,?_⟩
  · change t.sp+96 = _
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
end Quic.DeriveKeys.ARM64
