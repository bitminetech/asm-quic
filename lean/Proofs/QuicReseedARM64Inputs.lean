import Proofs.QuicReseedARM64Header
namespace Quic.Reseed.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

open Quic.MessageHash.ARM64 (writable)
def inputLog (base sp key entropy : Address) : List Event :=
  [⟨base+56,4,[(.read,key,16)]⟩,⟨base+60,4,[(.write,sp+24,16)]⟩,
   ⟨base+64,4,[(.read,key+16,16)]⟩,⟨base+68,4,[(.write,sp+40,16)]⟩,
   ⟨base+72,4,[(.read,entropy,16)]⟩,⟨base+76,4,[(.write,sp+56,16)]⟩,
   ⟨base+80,4,[(.read,entropy+16,16)]⟩,⟨base+84,4,[(.write,sp+72,16)]⟩]

theorem pair14 (e : Entry base delta s) (h : At s t base 14 3) :
    ∃ u, Path base delta t [⟨base+56,4,[(.read,key s,16)]⟩,
      ⟨base+60,4,[(.write,block s+24,16)]⟩] u ∧ At s u base 16 5 := by
  let a := slotAddr (key s) 0
  have ad : t.readReg64 (.gpr 27) + 224 = a := by
    unfold a slotAddr offset
    rw [← h.keyEq]
    unfold key;rw [BitVec.add_assoc];rfl
  have ad' : a+8 = slotAddr (key s) 1 := by
    unfold a slotAddr offset
    rw [BitVec.add_assoc];rfl
  have lo := h.data.rights.readable _ _ (e.keyR 0 (by decide))
  have hi := h.data.rights.readable _ _ (e.keyR 1 (by decide))
  have p := h.run e (by decide) (dec14 e) (getPair_eq _ _ _ _ _ ad lo (by rw [ad']; exact hi))
  let v := getPair t a
  have g : At s v base 15 3 := h.loaded a
  have first : v.sp + 24 = slotAddr (block s) 3 := by rw [g.sp];rfl
  have second : v.sp + 24 + 8 = slotAddr (block s) 4 := by rw [g.sp,BitVec.add_assoc];rfl
  have w := g.run e (by decide) (dec15 e) (putPair_eq _ _ _ (g.align e)
    (by rw [first]; exact g.write e (by decide))
    (by rw [second,writable g.data.rights];exact e.stageW 4 (by decide)))
  have x : reg v 9 = packed s 3 := h.data.source e (a:=key s) e.keyFree (j:=0) (by decide)
  have y : reg v 10 = packed s 4 := by
    change t.mem.read64 (a+8) = _
    rw [ad']
    exact h.data.source e (a:=key s) e.keyFree (j:=1) (by decide)
  simp only [observe,h.pc,h.keyEq] at p
  simp only [observe,g.pc,g.sp] at w
  exact ⟨_,p.trans w,g.pair (by decide) first second x y⟩

theorem pair16 (e : Entry base delta s) (h : At s t base 16 5) :
    ∃ u, Path base delta t [⟨base+64,4,[(.read,key s+16,16)]⟩,
      ⟨base+68,4,[(.write,block s+40,16)]⟩] u ∧ At s u base 18 7 := by
  let a := slotAddr (key s) 2
  have ad : t.readReg64 (.gpr 27) + 240 = a := by
    unfold a slotAddr offset
    rw [← h.keyEq]
    unfold key;rw [BitVec.add_assoc];rfl
  have ad' : a+8 = slotAddr (key s) 3 := by
    unfold a slotAddr offset
    rw [BitVec.add_assoc];rfl
  have lo := h.data.rights.readable _ _ (e.keyR 2 (by decide))
  have hi := h.data.rights.readable _ _ (e.keyR 3 (by decide))
  have p := h.run e (by decide) (dec16 e) (getPair_eq _ _ _ _ _ ad lo (by rw [ad']; exact hi))
  let v := getPair t a
  have g : At s v base 17 5 := h.loaded a
  have first : v.sp + 40 = slotAddr (block s) 5 := by rw [g.sp];rfl
  have second : v.sp + 40 + 8 = slotAddr (block s) 6 := by rw [g.sp,BitVec.add_assoc];rfl
  have w := g.run e (by decide) (dec17 e) (putPair_eq _ _ _ (g.align e)
    (by rw [first]; exact g.write e (by decide))
    (by rw [second,writable g.data.rights];exact e.stageW 6 (by decide)))
  have x : reg v 9 = packed s 5 := h.data.source e (a:=key s) e.keyFree (j:=2) (by decide)
  have y : reg v 10 = packed s 6 := by
    change t.mem.read64 (a+8) = _
    rw [ad']
    exact h.data.source e (a:=key s) e.keyFree (j:=3) (by decide)
  simp only [observe,h.pc,h.keyEq] at p
  simp only [observe,g.pc,g.sp] at w
  exact ⟨_,p.trans w,g.pair (by decide) first second x y⟩

theorem pair18 (e : Entry base delta s) (h : At s t base 18 7) :
    ∃ u, Path base delta t [⟨base+72,4,[(.read,entropy s,16)]⟩,
      ⟨base+76,4,[(.write,block s+56,16)]⟩] u ∧ At s u base 20 9 := by
  let a := slotAddr (entropy s) 0
  have ad : t.readReg64 (.gpr 0) + 0 = a := by
    unfold a slotAddr offset
    rw [← h.entropyEq]
    rfl
  have ad' : a+8 = slotAddr (entropy s) 1 := by
    unfold a slotAddr offset
    rw [BitVec.add_assoc];rfl
  have lo := h.data.rights.readable _ _ (e.entropyR 0 (by decide))
  have hi := h.data.rights.readable _ _ (e.entropyR 1 (by decide))
  have p := h.run e (by decide) (dec18 e) (getPair_eq _ _ _ _ _ ad lo (by rw [ad']; exact hi))
  let v := getPair t a
  have g : At s v base 19 7 := h.loaded a
  have first : v.sp + 56 = slotAddr (block s) 7 := by rw [g.sp];rfl
  have second : v.sp + 56 + 8 = slotAddr (block s) 8 := by rw [g.sp,BitVec.add_assoc];rfl
  have w := g.run e (by decide) (dec19 e) (putPair_eq _ _ _ (g.align e)
    (by rw [first]; exact g.write e (by decide))
    (by rw [second,writable g.data.rights];exact e.stageW 8 (by decide)))
  have x : reg v 9 = packed s 7 := h.data.source e (a:=entropy s) (fun q hq => (e.entropyFree q hq).1) (j:=0) (by decide)
  have y : reg v 10 = packed s 8 := by
    change t.mem.read64 (a+8) = _
    rw [ad']
    exact h.data.source e (a:=entropy s) (fun q hq => (e.entropyFree q hq).1) (j:=1) (by decide)
  simp only [observe,h.pc,h.entropyEq] at p
  simp only [observe,g.pc,g.sp] at w
  exact ⟨_,p.trans w,g.pair (by decide) first second x y⟩

theorem pair20 (e : Entry base delta s) (h : At s t base 20 9) :
    ∃ u, Path base delta t [⟨base+80,4,[(.read,entropy s+16,16)]⟩,
      ⟨base+84,4,[(.write,block s+72,16)]⟩] u ∧ At s u base 22 11 := by
  let a := slotAddr (entropy s) 2
  have ad : t.readReg64 (.gpr 0) + 16 = a := by
    unfold a slotAddr offset
    rw [← h.entropyEq]
    rfl
  have ad' : a+8 = slotAddr (entropy s) 3 := by
    unfold a slotAddr offset
    rw [BitVec.add_assoc];rfl
  have lo := h.data.rights.readable _ _ (e.entropyR 2 (by decide))
  have hi := h.data.rights.readable _ _ (e.entropyR 3 (by decide))
  have p := h.run e (by decide) (dec20 e) (getPair_eq _ _ _ _ _ ad lo (by rw [ad']; exact hi))
  let v := getPair t a
  have g : At s v base 21 9 := h.loaded a
  have first : v.sp + 72 = slotAddr (block s) 9 := by rw [g.sp];rfl
  have second : v.sp + 72 + 8 = slotAddr (block s) 10 := by rw [g.sp,BitVec.add_assoc];rfl
  have w := g.run e (by decide) (dec21 e) (putPair_eq _ _ _ (g.align e)
    (by rw [first]; exact g.write e (by decide))
    (by rw [second,writable g.data.rights];exact e.stageW 10 (by decide)))
  have x : reg v 9 = packed s 9 := h.data.source e (a:=entropy s) (fun q hq => (e.entropyFree q hq).1) (j:=2) (by decide)
  have y : reg v 10 = packed s 10 := by
    change t.mem.read64 (a+8) = _
    rw [ad']
    exact h.data.source e (a:=entropy s) (fun q hq => (e.entropyFree q hq).1) (j:=3) (by decide)
  simp only [observe,h.pc,h.entropyEq] at p
  simp only [observe,g.pc,g.sp] at w
  exact ⟨_,p.trans w,g.pair (by decide) first second x y⟩

theorem inputs (e : Entry base delta s) (h : At s t base 14 3) :
    ∃ u, Path base delta t (inputLog base (block s) (key s) (entropy s)) u ∧ At s u base 22 11 := by
  obtain ⟨a,r,g⟩ := pair14 e h
  obtain ⟨b,w,f⟩ := pair16 e g
  obtain ⟨c,q,k⟩ := pair18 e f
  obtain ⟨d,x,l⟩ := pair20 e k
  exact ⟨d,r.trans (w.trans (q.trans x)),l⟩

end Quic.Reseed.ARM64
