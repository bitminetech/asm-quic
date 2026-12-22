import Proofs.QuicReseedRISCV64Stage


noncomputable section
namespace Quic.Reseed.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Reseed.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


theorem place0 (e : Entry p base s perm) (h : Stage p base s t 28 0) :
    ∃ u, Path base t [quiet base 28,access base 32 true (slot s 14)] u ∧ Stage p base s u 34 1 := by
  obtain ⟨path,pos⟩ := h.pos.addi e (zero t) (.inl rfl) 5 (valid 5 (by decide)) 88 site28
  have next := h.temp pos
  obtain ⟨u,q,g⟩ := next.put e (by decide) (written pos (by decide)) site32 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place1 (e : Entry p base s perm) (h : Stage p base s t 34 1) :
    ∃ u, Path base t [quiet base 34,access base 36 true (slot s 15)] u ∧ Stage p base s u 38 2 := by
  obtain ⟨path,pos⟩ := h.pos.addi e (zero t) (.inl rfl) 5 (valid 5 (by decide)) 24 site34
  have next := h.temp pos
  obtain ⟨u,q,g⟩ := next.put e (by decide) (written pos (by decide)) site36 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place2 (e : Entry p base s perm) (h : Stage p base s t 38 2) :
    ∃ u, Path base t [quiet base 38,access base 42 true (slot s 16)] u ∧ Stage p base s u 44 3 := by
  obtain ⟨path,pos⟩ := h.pos.addi e (zero t) (.inl rfl) 5 (valid 5 (by decide)) 64 site38
  have next := h.temp pos
  obtain ⟨u,q,g⟩ := next.put e (by decide) (written pos (by decide)) site42 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place3 (e : Entry p base s perm) (h : Stage p base s t 44 3) :
    ∃ u, Path base t [access base 44 false (offset (key s) 0),access base 48 true (slot s 17)] u ∧ Stage p base s u 50 4 := by
  have addr : node s + sign_extend (m:=64) (224 : BitVec 12) = offset (key s) 0 := by
    simp only [offset,key,BitVec.add_assoc];rfl
  have src : key s = key s ∨ key s = entropy s := .inl rfl
  obtain ⟨path,pos⟩ := h.pos.load8 e h.bp (.inr (valid 25 (by decide))) 5 (valid 5 (by decide))
    _ site44 addr (.inr ⟨rfl,0,by decide,.inl rfl⟩) (sourceAlign e (i:=0) (by decide) src)
  have read : mappedBytes (view p t) (offset (key s) 0) 8 = value p s 3 :=
    h.source e (i:=0) (by decide) src
  rw [read] at path pos
  have seen : observe (offset base 44) 44 t = access base 44 false (offset (key s) 0) := by
    simp only [observe,access,reg25 h.bp]
    simp only [offset,key,BitVec.add_assoc];rfl
  rw [seen] at path
  have next := h.temp pos
  obtain ⟨u,q,g⟩ := next.put e (by decide) (written pos (by decide)) site48 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place4 (e : Entry p base s perm) (h : Stage p base s t 50 4) :
    ∃ u, Path base t [access base 50 false (offset (key s) 8),access base 54 true (slot s 18)] u ∧ Stage p base s u 56 5 := by
  have addr : node s + sign_extend (m:=64) (232 : BitVec 12) = offset (key s) 8 := by
    simp only [offset,key,BitVec.add_assoc];rfl
  have src : key s = key s ∨ key s = entropy s := .inl rfl
  obtain ⟨path,pos⟩ := h.pos.load8 e h.bp (.inr (valid 25 (by decide))) 5 (valid 5 (by decide))
    _ site50 addr (.inr ⟨rfl,1,by decide,.inl rfl⟩) (sourceAlign e (i:=1) (by decide) src)
  have read : mappedBytes (view p t) (offset (key s) 8) 8 = value p s 4 :=
    h.source e (i:=1) (by decide) src
  rw [read] at path pos
  have seen : observe (offset base 50) 50 t = access base 50 false (offset (key s) 8) := by
    simp only [observe,access,reg25 h.bp]
    simp only [offset,key,BitVec.add_assoc];rfl
  rw [seen] at path
  have next := h.temp pos
  obtain ⟨u,q,g⟩ := next.put e (by decide) (written pos (by decide)) site54 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place5 (e : Entry p base s perm) (h : Stage p base s t 56 5) :
    ∃ u, Path base t [access base 56 false (offset (key s) 16),access base 60 true (slot s 19)] u ∧ Stage p base s u 62 6 := by
  have addr : node s + sign_extend (m:=64) (240 : BitVec 12) = offset (key s) 16 := by
    simp only [offset,key,BitVec.add_assoc];rfl
  have src : key s = key s ∨ key s = entropy s := .inl rfl
  obtain ⟨path,pos⟩ := h.pos.load8 e h.bp (.inr (valid 25 (by decide))) 5 (valid 5 (by decide))
    _ site56 addr (.inr ⟨rfl,2,by decide,.inl rfl⟩) (sourceAlign e (i:=2) (by decide) src)
  have read : mappedBytes (view p t) (offset (key s) 16) 8 = value p s 5 :=
    h.source e (i:=2) (by decide) src
  rw [read] at path pos
  have seen : observe (offset base 56) 56 t = access base 56 false (offset (key s) 16) := by
    simp only [observe,access,reg25 h.bp]
    simp only [offset,key,BitVec.add_assoc];rfl
  rw [seen] at path
  have next := h.temp pos
  obtain ⟨u,q,g⟩ := next.put e (by decide) (written pos (by decide)) site60 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place6 (e : Entry p base s perm) (h : Stage p base s t 62 6) :
    ∃ u, Path base t [access base 62 false (offset (key s) 24),access base 66 true (slot s 20)] u ∧ Stage p base s u 68 7 := by
  have addr : node s + sign_extend (m:=64) (248 : BitVec 12) = offset (key s) 24 := by
    simp only [offset,key,BitVec.add_assoc];rfl
  have src : key s = key s ∨ key s = entropy s := .inl rfl
  obtain ⟨path,pos⟩ := h.pos.load8 e h.bp (.inr (valid 25 (by decide))) 5 (valid 5 (by decide))
    _ site62 addr (.inr ⟨rfl,3,by decide,.inl rfl⟩) (sourceAlign e (i:=3) (by decide) src)
  have read : mappedBytes (view p t) (offset (key s) 24) 8 = value p s 6 :=
    h.source e (i:=3) (by decide) src
  rw [read] at path pos
  have seen : observe (offset base 62) 62 t = access base 62 false (offset (key s) 24) := by
    simp only [observe,access,reg25 h.bp]
    simp only [offset,key,BitVec.add_assoc];rfl
  rw [seen] at path
  have next := h.temp pos
  obtain ⟨u,q,g⟩ := next.put e (by decide) (written pos (by decide)) site66 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place7 (e : Entry p base s perm) (h : Stage p base s t 68 7) :
    ∃ u, Path base t [access base 68 false (offset (entropy s) 0),access base 72 true (slot s 21)] u ∧ Stage p base s u 74 8 := by
  have addr : entropy s + sign_extend (m:=64) (0 : BitVec 12) = offset (entropy s) 0 := by
    rfl
  have src : entropy s = key s ∨ entropy s = entropy s := .inr rfl
  obtain ⟨path,pos⟩ := h.pos.load8 e h.arg (.inr (valid 10 (by decide))) 5 (valid 5 (by decide))
    _ site68 addr (.inr ⟨rfl,0,by decide,.inr rfl⟩) (sourceAlign e (i:=0) (by decide) src)
  have read : mappedBytes (view p t) (offset (entropy s) 0) 8 = value p s 7 :=
    h.source e (i:=0) (by decide) src
  rw [read] at path pos
  have seen : observe (offset base 68) 68 t = access base 68 false (offset (entropy s) 0) := by
    simp only [observe,access,reg10 h.arg]
    simp [offset]
  rw [seen] at path
  have next := h.temp pos
  obtain ⟨u,q,g⟩ := next.put e (by decide) (written pos (by decide)) site72 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place8 (e : Entry p base s perm) (h : Stage p base s t 74 8) :
    ∃ u, Path base t [access base 74 false (offset (entropy s) 8),access base 78 true (slot s 22)] u ∧ Stage p base s u 80 9 := by
  have addr : entropy s + sign_extend (m:=64) (8 : BitVec 12) = offset (entropy s) 8 := by
    rfl
  have src : entropy s = key s ∨ entropy s = entropy s := .inr rfl
  obtain ⟨path,pos⟩ := h.pos.load8 e h.arg (.inr (valid 10 (by decide))) 5 (valid 5 (by decide))
    _ site74 addr (.inr ⟨rfl,1,by decide,.inr rfl⟩) (sourceAlign e (i:=1) (by decide) src)
  have read : mappedBytes (view p t) (offset (entropy s) 8) 8 = value p s 8 :=
    h.source e (i:=1) (by decide) src
  rw [read] at path pos
  have seen : observe (offset base 74) 74 t = access base 74 false (offset (entropy s) 8) := by
    simp only [observe,access,reg10 h.arg]
    rfl
  rw [seen] at path
  have next := h.temp pos
  obtain ⟨u,q,g⟩ := next.put e (by decide) (written pos (by decide)) site78 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place9 (e : Entry p base s perm) (h : Stage p base s t 80 9) :
    ∃ u, Path base t [access base 80 false (offset (entropy s) 16),access base 84 true (slot s 23)] u ∧ Stage p base s u 86 10 := by
  have addr : entropy s + sign_extend (m:=64) (16 : BitVec 12) = offset (entropy s) 16 := by
    rfl
  have src : entropy s = key s ∨ entropy s = entropy s := .inr rfl
  obtain ⟨path,pos⟩ := h.pos.load8 e h.arg (.inr (valid 10 (by decide))) 5 (valid 5 (by decide))
    _ site80 addr (.inr ⟨rfl,2,by decide,.inr rfl⟩) (sourceAlign e (i:=2) (by decide) src)
  have read : mappedBytes (view p t) (offset (entropy s) 16) 8 = value p s 9 :=
    h.source e (i:=2) (by decide) src
  rw [read] at path pos
  have seen : observe (offset base 80) 80 t = access base 80 false (offset (entropy s) 16) := by
    simp only [observe,access,reg10 h.arg]
    rfl
  rw [seen] at path
  have next := h.temp pos
  obtain ⟨u,q,g⟩ := next.put e (by decide) (written pos (by decide)) site84 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

theorem place10 (e : Entry p base s perm) (h : Stage p base s t 86 10) :
    ∃ u, Path base t [access base 86 false (offset (entropy s) 24),access base 90 true (slot s 24)] u ∧ Stage p base s u 92 11 := by
  have addr : entropy s + sign_extend (m:=64) (24 : BitVec 12) = offset (entropy s) 24 := by
    rfl
  have src : entropy s = key s ∨ entropy s = entropy s := .inr rfl
  obtain ⟨path,pos⟩ := h.pos.load8 e h.arg (.inr (valid 10 (by decide))) 5 (valid 5 (by decide))
    _ site86 addr (.inr ⟨rfl,3,by decide,.inr rfl⟩) (sourceAlign e (i:=3) (by decide) src)
  have read : mappedBytes (view p t) (offset (entropy s) 24) 8 = value p s 10 :=
    h.source e (i:=3) (by decide) src
  rw [read] at path pos
  have seen : observe (offset base 86) 86 t = access base 86 false (offset (entropy s) 24) := by
    simp only [observe,access,reg10 h.arg]
    rfl
  rw [seen] at path
  have next := h.temp pos
  obtain ⟨u,q,g⟩ := next.put e (by decide) (written pos (by decide)) site90 rfl (by
    simp only [observe,access,reg2 next.sp];rfl)
  exact ⟨u,path.trans q,g⟩

def inputLog (base : Address) (s : RAMMachine) : List Event :=
  [quiet base 28,access base 32 true (slot s 14)] ++
  [quiet base 34,access base 36 true (slot s 15)] ++
  [quiet base 38,access base 42 true (slot s 16)] ++
  [access base 44 false (offset (key s) 0),access base 48 true (slot s 17)] ++
  [access base 50 false (offset (key s) 8),access base 54 true (slot s 18)] ++
  [access base 56 false (offset (key s) 16),access base 60 true (slot s 19)] ++
  [access base 62 false (offset (key s) 24),access base 66 true (slot s 20)] ++
  [access base 68 false (offset (entropy s) 0),access base 72 true (slot s 21)] ++
  [access base 74 false (offset (entropy s) 8),access base 78 true (slot s 22)] ++
  [access base 80 false (offset (entropy s) 16),access base 84 true (slot s 23)] ++
  [access base 86 false (offset (entropy s) 24),access base 90 true (slot s 24)]

theorem inputs (e : Entry p base s perm) (h : Pushed p base s t 13) :
    ∃ u, Path base t (inputLog base s) u ∧ Stage p base s u 92 11 := by
  obtain ⟨_,p0,h0⟩ := place0 e (start h)
  obtain ⟨_,p1,h1⟩ := place1 e h0
  obtain ⟨_,p2,h2⟩ := place2 e h1
  obtain ⟨_,p3,h3⟩ := place3 e h2
  obtain ⟨_,p4,h4⟩ := place4 e h3
  obtain ⟨_,p5,h5⟩ := place5 e h4
  obtain ⟨_,p6,h6⟩ := place6 e h5
  obtain ⟨_,p7,h7⟩ := place7 e h6
  obtain ⟨_,p8,h8⟩ := place8 e h7
  obtain ⟨_,p9,h9⟩ := place9 e h8
  obtain ⟨_,p10,h10⟩ := place10 e h9
  exact ⟨_,p0.trans (p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans (p7.trans (p8.trans (p9.trans (p10)))))))))),h10⟩

end Quic.Reseed.RISCV64
