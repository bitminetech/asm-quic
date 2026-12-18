import Proofs.QuicCertExtsX86Pair

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



def localAt (b : Buffers) (d : Nat) : Address := frameBase b + BitVec.ofNat 64 d

theorem localCell (g : Geometry os.profile a.b) {d : Nat} (hd : d+8 ≤ 32) :
    inside (a.b.scratch os.profile) (localAt a.b d) 8 ∧
    (localAt a.b d).toNat = workStart os.profile a.b + 8 + d ∧
    (localAt a.b d).toNat + 8 ≤ (a.b.stage os.profile).toNat := by
  obtain ⟨here,start,_⟩ := returnCell g
  have limit := (g.slotInside (off := 0) (n := 8) (by decide) (by decide)).1
  simp [Buffers.slot] at limit
  have pos := g.facts.fp
  have high := a.b.sp.isLt
  have room := g.facts.stop
  have eq : a.b.stage os.profile = frameBase a.b + BitVec.ofNat 64 32 := by cases os <;> rfl
  have low : 1360 ≤ a.b.sp.toNat := by have := g.below; cases os <;> exact this
  have atFrame : (frameBase a.b).toNat = a.b.sp.toNat - 1352 := by
    unfold frameBase
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 1352 ≤ _; omega)];rfl
  rw [←frame_eq _ os] at pos
  have large : 8 ≤ (frameBase a.b).toNat := by
    omega
  have top : (frameBase a.b).toNat + 32 < 2^64 := by omega
  have atStage : (a.b.stage os.profile).toNat = (frameBase a.b).toNat + 32 := by
    rw [eq,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : 32 < 2^64),
      Nat.mod_eq_of_lt top]
  have sub : (frameBase a.b-8).toNat = (frameBase a.b).toNat-8 := by
    exact BitVec.toNat_sub_of_le large
  unfold inside at *
  unfold localAt
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : d < 2^64),Nat.mod_eq_of_lt (by omega)]
  omega

theorem putLocal (e : Loaded load a) {d : Nat} {v : Address} (hd : d+8 ≤ 32)
    (f : Framed a s) (b : Bank a (bytes s.mem))
    (store : t.mem = s.mem.writeSize .q (localAt a.b d) v) :
    Framed a t ∧ Bank a (bytes t.mem) ∧ Work os.profile a.b (bytes s.mem) (bytes t.mem) ∧
      wordAt (bytes t.mem) (localAt a.b d) = v ∧
      ∀ j, j+8 ≤ 32 → (j+8 ≤ d ∨ d+8 ≤ j) →
        wordAt (bytes t.mem) (localAt a.b j) = wordAt (bytes s.mem) (localAt a.b j) := by
  obtain ⟨insideCell,lo,hi⟩ := localCell e.geometry hd
  obtain ⟨frame,mem⟩ := store_at e f (.inr insideCell) store
  have work : Work os.profile a.b (bytes s.mem) (bytes t.mem) := by
    rw [mem]
    exact ChangedWithin.store _ _ (by omega) (by omega)
  refine ⟨frame,bank_update e b work.localChange,work,?_,?_⟩
  · rw [mem,wordWritten]
  · intro j hj sep
    have := (localCell e.geometry hj).2.1
    rw [mem];exact wordPreserved _ _ _ _ (by omega)

structure Measured (a : Invocation os) (s : Cpu) (off pos width stop n : Nat) : Prop where
  ready : Ready a s off (pos+width) n
  limit : s.regs.r13 = BitVec.ofNat 64 stop
  first : wordAt (bytes s.mem) (localAt a.b 0) = BitVec.ofNat 64 pos
  widthWord : wordAt (bytes s.mem) (localAt a.b 8) = BitVec.ofNat 64 width


end Quic.CertExts.X86_64
