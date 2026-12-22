import Proofs.QuicMaybeKeyUpdateARM64Retained
import Proofs.QuicMaybeKeyUpdateARM64Prefix
namespace Quic.MaybeKeyUpdate.ARM64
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
  pc : t.pc = base+144
  sp : t.sp = stack s
  live : t.status = .Running
  keep : Retained s.mem t.mem
  code : HasImage base t.mem
  slots : ∀ i < 96, t.mem.cells (offset (stack s) i) = (saves s 6).cells (offset (stack s) i)

theorem savedWord (_e : Entry base s) (h : Written base s t) {k : Nat} (fit : k < 12) :
    t.mem.read64 (Quic.TlsHash.ARM64.slot (stack s) k) = (saves s 6).read64 (Quic.TlsHash.ARM64.slot (stack s) k) := by
  apply read64_agrees
  intro i hi
  change t.mem.cells (offset (stack s) (8*k) + BitVec.ofNat 64 i) = (saves s 6).cells (offset (stack s) (8*k) + BitVec.ofNat 64 i)
  rw [addOffset]
  exact h.slots _ (by omega)

theorem savedPairRead (e : Entry base s) (h : Written base s t) (k : Nat) (fit : k < 6) :
    t.mem.read64 (Quic.TlsHash.ARM64.slot (stack s) (2*k)) = s.readReg64 (saveOrder k).1 ∧
    t.mem.read64 (Quic.TlsHash.ARM64.slot (stack s) (2*k+1)) = s.readReg64 (saveOrder k).2 := by
  rw [savedWord e h (by omega),savedWord e h (by omega)]
  exact saved_pair _ _ 6 (by decide) fit

def restoreLog (base a : Address) : List Event :=
  [⟨base+144,4,[(.read,a+80,16)]⟩,
   ⟨base+148,4,[(.read,a+64,16)]⟩,
   ⟨base+152,4,[(.read,a+48,16)]⟩,
   ⟨base+156,4,[(.read,a+32,16)]⟩,
   ⟨base+160,4,[(.read,a+16,16)]⟩,
   ⟨base+164,4,[(.read,a,16)]⟩,⟨base+168,4,[]⟩]

theorem restorePath (e : Entry base s) (h : Written base s t) :
    ∃ v, Path base t (restoreLog base (stack s)) v ∧ v.mem = t.mem ∧ v.sp = s.sp ∧
      v.pc = reg s 30 ∧ v.status = .Running ∧ reg v 0 = reg t 0 ∧
      (∀ r : Fin 11, reg v (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) := by
  have code := h.code
  have aligned : t.spAligned = true := by
    simpa [State.spAligned,h.sp] using e.innerAligned
  have read (n : Nat) (hn : n < 12) : t.mem.canRead (Quic.TlsHash.ARM64.slot (stack s) n) 8 = true :=
    h.keep.readable _ _ (e.readStack n (by omega))
  let v23 := t
  have pc23 : v23.pc = base+144 := h.pc
  have l23 : t.mem.canRead (t.sp+80) 8 = true := by
    rw [h.sp]
    exact read 10 (by decide)
  have r23 : t.mem.canRead (t.sp+80+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact read 11 (by decide)
  have p23 := one (s:=v23) (k:=36) code (by decide) pc23 h.live dec36
    (op36_eq _ _ aligned l23 r23)
  let v24 := op36 v23
  change Path base v23 [⟨base+144,4,[(.read,t.sp+80,16)]⟩] v24 at p23
  rw [h.sp] at p23
  have pc24 : v24.pc = base+148 := by
    change v23.pc+4 = _
    rw [pc23,BitVec.add_assoc];rfl
  have left27 : t.mem.read64 (t.sp+80) = reg s 27 := by
    rw [h.sp]
    exact (savedPairRead e h 5 (by decide)).1
  have right28 : t.mem.read64 (t.sp+80+8) = reg s 28 := by
    rw [h.sp,BitVec.add_assoc]
    exact (savedPairRead e h 5 (by decide)).2
  have l24 : t.mem.canRead (t.sp+64) 8 = true := by
    rw [h.sp]
    exact read 8 (by decide)
  have r24 : t.mem.canRead (t.sp+64+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact read 9 (by decide)
  have p24 := one (s:=v24) (k:=37) code (by decide) pc24 h.live dec37
    (op37_eq _ _ aligned l24 r24)
  let v25 := op37 v24
  change Path base v24 [⟨base+148,4,[(.read,t.sp+64,16)]⟩] v25 at p24
  rw [h.sp] at p24
  have pc25 : v25.pc = base+152 := by
    change v24.pc+4 = _
    rw [pc24,BitVec.add_assoc];rfl
  have left25 : t.mem.read64 (t.sp+64) = reg s 25 := by
    rw [h.sp]
    exact (savedPairRead e h 4 (by decide)).1
  have right26 : t.mem.read64 (t.sp+64+8) = reg s 26 := by
    rw [h.sp,BitVec.add_assoc]
    exact (savedPairRead e h 4 (by decide)).2
  have l25 : t.mem.canRead (t.sp+48) 8 = true := by
    rw [h.sp]
    exact read 6 (by decide)
  have r25 : t.mem.canRead (t.sp+48+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact read 7 (by decide)
  have p25 := one (s:=v25) (k:=38) code (by decide) pc25 h.live dec38
    (op38_eq _ _ aligned l25 r25)
  let v26 := op38 v25
  change Path base v25 [⟨base+152,4,[(.read,t.sp+48,16)]⟩] v26 at p25
  rw [h.sp] at p25
  have pc26 : v26.pc = base+156 := by
    change v25.pc+4 = _
    rw [pc25,BitVec.add_assoc];rfl
  have left23 : t.mem.read64 (t.sp+48) = reg s 23 := by
    rw [h.sp]
    exact (savedPairRead e h 3 (by decide)).1
  have right24 : t.mem.read64 (t.sp+48+8) = reg s 24 := by
    rw [h.sp,BitVec.add_assoc]
    exact (savedPairRead e h 3 (by decide)).2
  have l26 : t.mem.canRead (t.sp+32) 8 = true := by
    rw [h.sp]
    exact read 4 (by decide)
  have r26 : t.mem.canRead (t.sp+32+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact read 5 (by decide)
  have p26 := one (s:=v26) (k:=39) code (by decide) pc26 h.live dec39
    (op39_eq _ _ aligned l26 r26)
  let v27 := op39 v26
  change Path base v26 [⟨base+156,4,[(.read,t.sp+32,16)]⟩] v27 at p26
  rw [h.sp] at p26
  have pc27 : v27.pc = base+160 := by
    change v26.pc+4 = _
    rw [pc26,BitVec.add_assoc];rfl
  have left21 : t.mem.read64 (t.sp+32) = reg s 21 := by
    rw [h.sp]
    exact (savedPairRead e h 2 (by decide)).1
  have right22 : t.mem.read64 (t.sp+32+8) = reg s 22 := by
    rw [h.sp,BitVec.add_assoc]
    exact (savedPairRead e h 2 (by decide)).2
  have l27 : t.mem.canRead (t.sp+16) 8 = true := by
    rw [h.sp]
    exact read 2 (by decide)
  have r27 : t.mem.canRead (t.sp+16+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact read 3 (by decide)
  have p27 := one (s:=v27) (k:=40) code (by decide) pc27 h.live dec40
    (op40_eq _ _ aligned l27 r27)
  let v28 := op40 v27
  change Path base v27 [⟨base+160,4,[(.read,t.sp+16,16)]⟩] v28 at p27
  rw [h.sp] at p27
  have pc28 : v28.pc = base+164 := by
    change v27.pc+4 = _
    rw [pc27,BitVec.add_assoc];rfl
  have left19 : t.mem.read64 (t.sp+16) = reg s 19 := by
    rw [h.sp]
    exact (savedPairRead e h 1 (by decide)).1
  have right20 : t.mem.read64 (t.sp+16+8) = reg s 20 := by
    rw [h.sp,BitVec.add_assoc]
    exact (savedPairRead e h 1 (by decide)).2
  have l28 : t.mem.canRead (t.sp) 8 = true := by
    rw [h.sp]
    simpa [Quic.TlsHash.ARM64.slot] using read 0 (by decide)
  have r28 : t.mem.canRead (t.sp+8) 8 = true := by
    rw [h.sp]
    exact read 1 (by decide)
  have p28 := one (s:=v28) (k:=41) code (by decide) pc28 h.live dec41
    (op41_eq _ _ aligned l28 r28)
  let v29 := op41 v28
  change Path base v28 [⟨base+164,4,[(.read,t.sp,16)]⟩] v29 at p28
  rw [h.sp] at p28
  have pc29 : v29.pc = base+168 := by
    change v28.pc+4 = _
    rw [pc28,BitVec.add_assoc];rfl
  have left29 : t.mem.read64 (t.sp) = reg s 29 := by
    rw [h.sp]
    have eq := (savedPairRead e h 0 (by decide)).1
    rw [show Quic.TlsHash.ARM64.slot (stack s) (2*0) = stack s from BitVec.add_zero _] at eq
    exact eq
  have right30 : t.mem.read64 (t.sp+8) = reg s 30 := by
    rw [h.sp]
    exact (savedPairRead e h 0 (by decide)).2
  have p29 := one (s:=v29) (k:=42) code (by decide) pc29 h.live dec42 (op42_eq _ _)
  refine ⟨op42 v29,p23.trans (p24.trans (p25.trans (p26.trans (p27.trans (p28.trans p29))))),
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
end Quic.MaybeKeyUpdate.ARM64
