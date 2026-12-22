import Proofs.QuicRandomRISCV64Stage


noncomputable section
namespace Quic.Random.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Random.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z : RAMMachine}

theorem place0 (e : Entry p base s perm) (h : Stage p base s z t 36 0) :
    ∃ u, Path base t [quiet base 36,access base 40 true (slot s 14)] u ∧ Stage p base s z u 42 1 := by
  obtain ⟨path,pos⟩ := h.pos.addi e (zero t) (.inl rfl) 5 (valid 5 (by decide)) 64 site36
  have next := h.temp pos
  obtain ⟨u,q,g,x⟩ := next.put e (by decide) (written pos (by decide)) site40 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place1 (e : Entry p base s perm) (h : Stage p base s z t 42 1) :
    ∃ u, Path base t [quiet base 42,access base 44 true (slot s 15)] u ∧ Stage p base s z u 46 2 := by
  obtain ⟨path,pos⟩ := h.pos.addi e (zero t) (.inl rfl) 5 (valid 5 (by decide)) 24 site42
  have next := h.temp pos
  obtain ⟨u,q,g,x⟩ := next.put e (by decide) (written pos (by decide)) site44 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place2 (e : Entry p base s perm) (h : Stage p base s z t 46 2) :
    ∃ u, Path base t [quiet base 46,access base 50 true (slot s 16)] u ∧ Stage p base s z u 52 3 := by
  obtain ⟨path,pos⟩ := h.pos.addi e (zero t) (.inl rfl) 5 (valid 5 (by decide)) 40 site46
  have next := h.temp pos
  obtain ⟨u,q,g,x⟩ := next.put e (by decide) (written pos (by decide)) site50 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place3 (e : Entry p base s perm) (h : Stage p base s z t 52 3) :
    ∃ u, Path base t [access base 52 false (offset (key s) 0),access base 56 true (slot s 17)] u ∧ Stage p base s z u 58 4 := by
  have addr : node s + sign_extend (m:=64) (224 : BitVec 12) = offset (key s) 0 := by
    simp only [offset,key,BitVec.add_assoc];rfl
  obtain ⟨path,pos⟩ := h.pos.load8 e h.bp (.inr (valid 25 (by decide))) 5 (valid 5 (by decide))
    _ site52 addr (.inr (.inl ⟨rfl,0,by decide,rfl⟩)) (sourceAlign e (i:=0) (by decide))
  have read : mappedBytes (view p t) (offset (key s) 0) 8 = value p s z 3 :=
    h.source e (i:=0) (by decide)
  rw [read] at path pos
  have seen : observe (offset base 52) 52 t = access base 52 false (offset (key s) 0) := by
    simp only [observe,access,reg25 h.bp]
    simp only [offset,key,BitVec.add_assoc];rfl
  rw [seen] at path
  have next := h.temp pos
  obtain ⟨u,q,g,x⟩ := next.put e (by decide) (written pos (by decide)) site56 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place4 (e : Entry p base s perm) (h : Stage p base s z t 58 4) :
    ∃ u, Path base t [access base 58 false (offset (key s) 8),access base 62 true (slot s 18)] u ∧ Stage p base s z u 64 5 := by
  have addr : node s + sign_extend (m:=64) (232 : BitVec 12) = offset (key s) 8 := by
    simp only [offset,key,BitVec.add_assoc];rfl
  obtain ⟨path,pos⟩ := h.pos.load8 e h.bp (.inr (valid 25 (by decide))) 5 (valid 5 (by decide))
    _ site58 addr (.inr (.inl ⟨rfl,1,by decide,rfl⟩)) (sourceAlign e (i:=1) (by decide))
  have read : mappedBytes (view p t) (offset (key s) 8) 8 = value p s z 4 :=
    h.source e (i:=1) (by decide)
  rw [read] at path pos
  have seen : observe (offset base 58) 58 t = access base 58 false (offset (key s) 8) := by
    simp only [observe,access,reg25 h.bp]
    simp only [offset,key,BitVec.add_assoc];rfl
  rw [seen] at path
  have next := h.temp pos
  obtain ⟨u,q,g,x⟩ := next.put e (by decide) (written pos (by decide)) site62 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place5 (e : Entry p base s perm) (h : Stage p base s z t 64 5) :
    ∃ u, Path base t [access base 64 false (offset (key s) 16),access base 68 true (slot s 19)] u ∧ Stage p base s z u 70 6 := by
  have addr : node s + sign_extend (m:=64) (240 : BitVec 12) = offset (key s) 16 := by
    simp only [offset,key,BitVec.add_assoc];rfl
  obtain ⟨path,pos⟩ := h.pos.load8 e h.bp (.inr (valid 25 (by decide))) 5 (valid 5 (by decide))
    _ site64 addr (.inr (.inl ⟨rfl,2,by decide,rfl⟩)) (sourceAlign e (i:=2) (by decide))
  have read : mappedBytes (view p t) (offset (key s) 16) 8 = value p s z 5 :=
    h.source e (i:=2) (by decide)
  rw [read] at path pos
  have seen : observe (offset base 64) 64 t = access base 64 false (offset (key s) 16) := by
    simp only [observe,access,reg25 h.bp]
    simp only [offset,key,BitVec.add_assoc];rfl
  rw [seen] at path
  have next := h.temp pos
  obtain ⟨u,q,g,x⟩ := next.put e (by decide) (written pos (by decide)) site68 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place6 (e : Entry p base s perm) (h : Stage p base s z t 70 6) :
    ∃ u, Path base t [access base 70 false (offset (key s) 24),access base 74 true (slot s 20)] u ∧ Stage p base s z u 76 7 := by
  have addr : node s + sign_extend (m:=64) (248 : BitVec 12) = offset (key s) 24 := by
    simp only [offset,key,BitVec.add_assoc];rfl
  obtain ⟨path,pos⟩ := h.pos.load8 e h.bp (.inr (valid 25 (by decide))) 5 (valid 5 (by decide))
    _ site70 addr (.inr (.inl ⟨rfl,3,by decide,rfl⟩)) (sourceAlign e (i:=3) (by decide))
  have read : mappedBytes (view p t) (offset (key s) 24) 8 = value p s z 6 :=
    h.source e (i:=3) (by decide)
  rw [read] at path pos
  have seen : observe (offset base 70) 70 t = access base 70 false (offset (key s) 24) := by
    simp only [observe,access,reg25 h.bp]
    simp only [offset,key,BitVec.add_assoc];rfl
  rw [seen] at path
  have next := h.temp pos
  obtain ⟨u,q,g,x⟩ := next.put e (by decide) (written pos (by decide)) site74 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place7 (e : Entry p base s perm) (h : Stage p base s z t 76 7) :
    ∃ u, Path base t [access base 76 false (offset (key s) 32),access base 80 true (slot s 21)] u ∧ Stage p base s z u 82 8 ∧
      HasWord u 5 (rd p z (counter s)) := by
  have addr : node s + sign_extend (m:=64) (256 : BitVec 12) = offset (key s) 32 := by
    simp only [offset,key,BitVec.add_assoc];rfl
  obtain ⟨path,pos⟩ := h.pos.load8 e h.bp (.inr (valid 25 (by decide))) 5 (valid 5 (by decide))
    _ site76 addr (.inr (.inl ⟨rfl,4,by decide,rfl⟩)) (sourceAlign e (i:=4) (by decide))
  have read : mappedBytes (view p t) (offset (key s) 32) 8 = value p s z 7 :=
    h.source e (i:=4) (by decide)
  rw [read] at path pos
  have seen : observe (offset base 76) 76 t = access base 76 false (offset (key s) 32) := by
    simp only [observe,access,reg25 h.bp]
    simp only [offset,key,BitVec.add_assoc];rfl
  rw [seen] at path
  have next := h.temp pos
  obtain ⟨u,q,g,x⟩ := next.put e (by decide) (written pos (by decide)) site80 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g,x⟩

def inputLog (base : Address) (s : RAMMachine) : List Event :=
  [quiet base 36,access base 40 true (slot s 14)] ++
  [quiet base 42,access base 44 true (slot s 15)] ++
  [quiet base 46,access base 50 true (slot s 16)] ++
  [access base 52 false (offset (key s) 0),access base 56 true (slot s 17)] ++
  [access base 58 false (offset (key s) 8),access base 62 true (slot s 18)] ++
  [access base 64 false (offset (key s) 16),access base 68 true (slot s 19)] ++
  [access base 70 false (offset (key s) 24),access base 74 true (slot s 20)] ++
  [access base 76 false (offset (key s) 32),access base 80 true (slot s 21)]

theorem inputs (e : Entry p base s perm) (h : Stage p base s z t 36 0) :
    ∃ u, Path base t (inputLog base s) u ∧ Stage p base s z u 82 8 ∧
      HasWord u 5 (rd p z (counter s)) := by
  obtain ⟨_,p0,h0⟩ := place0 e h
  obtain ⟨_,p1,h1⟩ := place1 e h0
  obtain ⟨_,p2,h2⟩ := place2 e h1
  obtain ⟨_,p3,h3⟩ := place3 e h2
  obtain ⟨_,p4,h4⟩ := place4 e h3
  obtain ⟨_,p5,h5⟩ := place5 e h4
  obtain ⟨_,p6,h6⟩ := place6 e h5
  obtain ⟨_,p7,h7⟩ := place7 e h6
  exact ⟨_,p0.trans (p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans p7)))))),h7⟩

end Quic.Random.RISCV64
