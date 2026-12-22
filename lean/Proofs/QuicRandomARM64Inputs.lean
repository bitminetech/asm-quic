import Proofs.QuicRandomARM64Header
namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}



open Quic.MessageHash.ARM64 (writable)
variable {z : State} {off n : Nat}

theorem pair17 (e : Entry base delta s) (h : At s z t base 17 3) :
    ∃ u, Path base delta t [⟨base+68,4,[(.read,key s,16)]⟩,
      ⟨base+72,4,[(.write,buf s+24,16)]⟩] u ∧ At s z u base 19 5 := by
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
  have p := h.run e (by decide) (dec17 e) (getPair_eq _ _ _ _ _ ad lo (by rw [ad']; exact hi))
  let v := getPair t a
  have g : At s z v base 18 3 := h.loaded a
  have first : v.sp + 24 = slotAddr (buf s) 3 := by rw [g.sp];rfl
  have second : v.sp + 24 + 8 = slotAddr (buf s) 4 := by rw [g.sp,BitVec.add_assoc];rfl
  have w := g.run e (by decide) (dec18 e) (putPair_eq _ _ _ (g.align e)
    (by rw [first]; exact g.write e (by decide))
    (by rw [second,writable g.data.rights];exact e.stageW 4 (by decide)))
  have x : reg v 9 = packed s z 3 := h.data.source e (j:=0) (by decide)
  have y : reg v 10 = packed s z 4 := by
    change t.mem.read64 (a+8) = _
    rw [ad']
    exact h.data.source e (j:=1) (by decide)
  simp only [observe,h.keyEq] at p
  simp only [observe,g.sp] at w
  exact ⟨_,p.trans w,g.pair (by decide) first second x y⟩

theorem pair19 (e : Entry base delta s) (h : At s z t base 19 5) :
    ∃ u, Path base delta t [⟨base+76,4,[(.read,key s+16,16)]⟩,
      ⟨base+80,4,[(.write,buf s+40,16)]⟩] u ∧ At s z u base 21 7 := by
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
  have p := h.run e (by decide) (dec19 e) (getPair_eq _ _ _ _ _ ad lo (by rw [ad']; exact hi))
  let v := getPair t a
  have g : At s z v base 20 5 := h.loaded a
  have first : v.sp + 40 = slotAddr (buf s) 5 := by rw [g.sp];rfl
  have second : v.sp + 40 + 8 = slotAddr (buf s) 6 := by rw [g.sp,BitVec.add_assoc];rfl
  have w := g.run e (by decide) (dec20 e) (putPair_eq _ _ _ (g.align e)
    (by rw [first]; exact g.write e (by decide))
    (by rw [second,writable g.data.rights];exact e.stageW 6 (by decide)))
  have x : reg v 9 = packed s z 5 := h.data.source e (j:=2) (by decide)
  have y : reg v 10 = packed s z 6 := by
    change t.mem.read64 (a+8) = _
    rw [ad']
    exact h.data.source e (j:=3) (by decide)
  simp only [observe,h.keyEq] at p
  simp only [observe,g.sp] at w
  exact ⟨_,p.trans w,g.pair (by decide) first second x y⟩


theorem ctrAddr (h : key t = key s) : reg t 27+256 = counter s := by
  rw [counter,← h,key,BitVec.add_assoc];rfl

theorem loadCounter (e : Entry base delta s) (h : At s z t base 21 7) :
    ∃ u, Path base delta t [⟨base+84,4,[(.read,counter s,8)]⟩,
      ⟨base+88,4,[(.write,buf s+56,8)]⟩] u ∧ At s z u base 23 8 ∧
      reg u 9 = z.mem.read64 (counter s) := by
  have addr := ctrAddr h.keyEq
  have grant : t.mem.canRead (reg t 27+256) 8 = true := by
    rw [addr]
    exact h.data.rights.readable _ _ (e.keyR 4 (by decide))
  have p := h.run e (by decide) (dec21 e) (op21_eq _ _ grant)
  let v := op21 t
  have g : At s z v base 22 7 := ⟨h.next,h.live,h.sp,h.keyEq,h.cursor,h.remaining,h.prev,h.data⟩
  have read : reg v 9 = z.mem.read64 (counter s) := by
    change t.mem.read64 (reg t 27+256) = _
    rw [addr]
    exact h.data.source e (j:=4) (by decide)
  have dst : v.sp+56 = slotAddr (buf s) 7 := by rw [g.sp];rfl
  have q := g.run e (by decide) (dec22 e) (putWord_eq _ _ _ (g.align e)
    (by rw [dst];exact g.write e (by decide)))
  simp only [observe,counter,h.keyEq] at p
  simp only [observe,g.sp] at q
  exact ⟨_,p.trans q,g.put (by decide) dst read,read⟩

def inputLog (base : Address) (s : State) : List Event :=
  [⟨base+40,4,[]⟩] ++ headerLog base (buf s) ++
    [⟨base+68,4,[(.read,key s,16)]⟩,⟨base+72,4,[(.write,buf s+24,16)]⟩,
     ⟨base+76,4,[(.read,key s+16,16)]⟩,⟨base+80,4,[(.write,buf s+40,16)]⟩,
     ⟨base+84,4,[(.read,counter s,8)]⟩,⟨base+88,4,[(.write,buf s+56,8)]⟩]

theorem inputs (e : Entry base delta s) (h : Head base s off n z) (pos : 0 < n) :
    ∃ u, Path base delta z (inputLog base s) u ∧ At s z u base 23 8 ∧
      reg u 9 = z.mem.read64 (counter s) := by
  obtain ⟨_,p1,h1⟩ := beginRound e h pos
  obtain ⟨_,p2,h2⟩ := headerPath e h1
  obtain ⟨_,p3,h3⟩ := pair17 e h2
  obtain ⟨_,p4,h4⟩ := pair19 e h3
  obtain ⟨_,p5,h5⟩ := loadCounter e h4
  exact ⟨_,(p1.trans p2).trans (p3.trans (p4.trans p5)),h5⟩

#print axioms inputs
end Quic.Random.ARM64
