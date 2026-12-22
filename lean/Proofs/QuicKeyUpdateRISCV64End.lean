import Proofs.QuicKeyUpdateRISCV64Fields
noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {off : Nat}


open Quic.NextRxKeys.RISCV64 (wordRead)

def counterLog (base : Address) (s : RAMMachine) : List Event :=
  [⟨offset base 374,fetchWidth (offset base 374) 374,[(.read,(conn s)+1992,8)]⟩,
   quiet base 378,
   ⟨offset base 382,fetchWidth (offset base 382) 382,[(.write,(conn s)+1992,8)]⟩,
   ⟨offset base 386,fetchWidth (offset base 386) 386,[(.write,(conn s)+2016,8)]⟩,
   quiet base 390,
   ⟨offset base 392,fetchWidth (offset base 392) 392,[(.write,(conn s)+2000,8)]⟩]

theorem counterPath (e : Entry p base s perm) (h : Tail p s t) (pos : At p base s t 374) :
    ∃ u, Path base t (counterLog base s) u ∧ At p base s u 396 ∧ Tail p s u ∧
      Counters (bottom s) 1984 (pointers base s) (view p t).byteAt (view p u).byteAt := by
  let t378 := set t (offset base 378) 5 (phase (pointers base s) (view p t).byteAt)
  obtain ⟨p374,a378⟩ := pos.load8 e h.owner (.inr (valid 9 (by decide))) 5 (valid 5 (by decide)) 1992 site374
    (d:=field (pointers base s) 1992) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (.inl (fieldGrant s (i:=1992) (by decide))) (fieldAligned e (i:=1992) (by decide) (by decide))
  have val374 : mappedBytes (view p t) (field (pointers base s) 1992) 8 = (phase (pointers base s) (view p t).byteAt : Address) := by
    exact Quic.NextRxKeys.RISCV64.wordRead _ _
  rw [val374] at p374 a378
  change At p base s t378 378 at a378
  have obs374 : observe (offset base 374) 374 t =
      ⟨offset base 374,fetchWidth (offset base 374) 374,[(.read,(conn s)+1992,8)]⟩ := by rw [← reg9 h.owner];rfl
  rw [obs374] at p374
  have h378 : Tail p s t378 := h.setReg (by decide) (by decide) a378.frame
  have r378x5 : HasWord t378 5 (phase (pointers base s) (view p t).byteAt) := by
    exact (wrote _ _ _ _ (by decide))
  let t382 := set t378 (offset base 382) 5 ((phase (pointers base s) (view p t).byteAt : Address) ^^^ 1)
  obtain ⟨p378,a382⟩ := a378.xori e r378x5
  change At p base s t382 382 at a382
  have h382 : Tail p s t382 := h378.setReg (by decide) (by decide) a382.frame
  have r382x5 : HasWord t382 5 ((phase (pointers base s) (view p t).byteAt : Address) ^^^ 1) := by
    exact (wrote _ _ _ _ (by decide))
  let t386 := store p t382 (offset base 386) (field (pointers base s) 1992) 8 ((phase (pointers base s) (view p t).byteAt : Address) ^^^ 1)
  obtain ⟨p382,a386⟩ := a382.store8 e h382.owner r382x5 (.inr (valid 9 (by decide))) (.inr (valid 5 (by decide))) 1992 site382
    (d:=field (pointers base s) 1992) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (fieldGrant s (i:=1992) (by decide)) (fieldAligned e (i:=1992) (by decide) (by decide))
  change At p base s t386 386 at a386
  have obs382 : observe (offset base 382) 382 t382 =
      ⟨offset base 382,fetchWidth (offset base 382) 382,[(.write,(conn s)+1992,8)]⟩ := by rw [← reg9 h382.owner];rfl
  rw [obs382] at p382
  have h386 : Tail p s t386 := h382.fieldStore e (i:=1992) (by decide) a386.frame
  let t390 := store p t386 (offset base 390) (field (pointers base s) 2016) 8 (0)
  obtain ⟨p386,a390⟩ := a386.store8 e h386.owner (zero t386) (.inr (valid 9 (by decide))) (.inl rfl) 2016 site386
    (d:=field (pointers base s) 2016) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (fieldGrant s (i:=2016) (by decide)) (fieldAligned e (i:=2016) (by decide) (by decide))
  change At p base s t390 390 at a390
  have obs386 : observe (offset base 386) 386 t386 =
      ⟨offset base 386,fetchWidth (offset base 386) 386,[(.write,(conn s)+2016,8)]⟩ := by rw [← reg9 h386.owner];rfl
  rw [obs386] at p386
  have h390 : Tail p s t390 := h386.fieldStore e (i:=2016) (by decide) a390.frame
  let t392 := set t390 (offset base 392) 5 (-1)
  obtain ⟨p390,a392⟩ := a390.addi e (zero t390) (.inl rfl) 5 (valid 5 (by decide)) (-1) site390
  have val390 : (0 : Address) + sign_extend (m:=64) (-1 : BitVec 12) = (-1 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val390] at p390 a392
  change At p base s t392 392 at a392
  have h392 : Tail p s t392 := h390.setReg (by decide) (by decide) a392.frame
  have r392x5 : HasWord t392 5 (-1) := by
    exact (wrote _ _ _ _ (by decide))
  let t396 := store p t392 (offset base 396) (field (pointers base s) 2000) 8 (-1)
  obtain ⟨p392,a396⟩ := a392.store8 e h392.owner r392x5 (.inr (valid 9 (by decide))) (.inr (valid 5 (by decide))) 2000 site392
    (d:=field (pointers base s) 2000) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (fieldGrant s (i:=2000) (by decide)) (fieldAligned e (i:=2000) (by decide) (by decide))
  change At p base s t396 396 at a396
  have obs392 : observe (offset base 392) 392 t392 =
      ⟨offset base 392,fetchWidth (offset base 392) 392,[(.write,(conn s)+2000,8)]⟩ := by rw [← reg9 h392.owner];rfl
  rw [obs392] at p392
  have h396 : Tail p s t396 := h392.fieldStore e (i:=2000) (by decide) a396.frame
  refine ⟨t396,(p374.trans (p378.trans (p382.trans (p386.trans (p390.trans p392))))),a396,h396,?_,?_,?_,?_⟩
  · unfold phase
    rw [← wordRead]
    exact (otherField (t:=t392) (z:=offset base 396) (w:=-1) e (i:=2000) (j:=1992)
      (by decide) (by decide) (by decide)).trans
      ((otherField (t:=t386) (z:=offset base 390) (w:=0) e (i:=2016) (j:=1992)
        (by decide) (by decide) (by decide)).trans
        (readField (t:=t382) (z:=offset base 386) (w:=phase (pointers base s) (view p t).byteAt ^^^ 1)
          e (i:=1992) (by decide)))
  · rw [← wordRead]
    exact readField (t:=t392) (z:=offset base 396) (w:=-1) e (i:=2000) (by decide)
  · rw [← wordRead]
    exact (otherField (t:=t392) (z:=offset base 396) (w:=-1) e (i:=2000) (j:=2016)
      (by decide) (by decide) (by decide)).trans
      (readField (t:=t386) (z:=offset base 390) (w:=0) e (i:=2016) (by decide))
  · intro z far left right
    change ¬within (field (pointers base s) 1992) 16 z at left
    have low := e.inputs.loc (i:=1992) (by decide)
    have high := e.inputs.loc (i:=2000) (by decide)
    have earlier : ¬within (field (pointers base s) 1992) 8 z := by unfold within at *;omega
    have later : ¬within (field (pointers base s) 2000) 8 z := by unfold within at *;omega
    exact (fieldChange (t:=t392) (z:=offset base 396) (w:=-1) e (i:=2000) (by decide) z far later).trans
      ((fieldChange (t:=t386) (z:=offset base 390) (w:=0) e (i:=2016) (by decide) z far right).trans
        (fieldChange (t:=t382) (z:=offset base 386) (w:=phase (pointers base s) (view p t).byteAt ^^^ 1)
          e (i:=1992) (by decide) z far earlier))

end Quic.KeyUpdate.RISCV64
