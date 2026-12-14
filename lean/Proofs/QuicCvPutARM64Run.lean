import Proofs.QuicCvPutARM64Memory
import Proofs.QuicCvPutCopy

namespace Quic.CvPut.ARM64
open Arm64 Quic.Baseline
open Quic.Put24.Contract (Profile Load)
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

structure Copying (k : Public) (initial : Memory) (s : CPU) (i : Nat) : Prop where
  pc : s.pc = site k.entry (if i = 32 then 54 else 50)
  live : s.status = .Running
  img : Image k.entry s.mem
  src : reg s 1 = atOffset k.hash i
  dst : reg s 2 = atOffset k.output (122+i)
  count : (reg s 4).toNat + i = 32
  data : Writes (atOffset k.output 8) (part k initial.read8 i) initial.read8 s.mem.read8
  perm : s.mem.perm = initial.perm
  read : ∀ j < 32, s.mem.canRead (atOffset k.hash j) 1 = true

private theorem byteFrame (base : Address) (s : CPU) : CoreFrame s (afterByte base s) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    have distinct : r ≠ 1#5 ∧ r ≠ 4#5 ∧ r ≠ 2#5 ∧ r ≠ 3#5 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro eq; subst r; contradiction)
    simp [afterByte, State.setPC, State.setPState, State.setMem, State.writeReg64,
      RegFile.read, RegFile.write, distinct.1, distinct.2.1, distinct.2.2.1, distinct.2.2.2]
  · rfl

theorem copyRun {p : Profile} {k : Public} {initial : Memory} {s : CPU}
    (g : Geometry p 232 k) (ok : requiredSize ≤ k.capacity)
    (wr : ∀ j < 32, initial.canWrite (atOffset k.output (122+j)) 1 = true)
    (i n : Nat) (len : i+n = 32) (h : Copying k initial s i) :
    ∃ t : CPU, Segment k.entry k.resume s (events k (loop i n)) t ∧
      CoreFrame s t ∧ Copying k initial t 32 := by
  induction n generalizing i s with
  | zero =>
    have : i = 32 := len
    subst i
    exact ⟨s,.atEnd _,.refl _,h⟩
  | succ n ih =>
    have hi : i < 32 := by omega
    have pc := h.pc
    rw [if_neg (by omega : i ≠ 32)] at pc
    have apart (j : Nat) (hj : j < 232) : reg s 2 ≠ atOffset k.entry j := by
      rw [h.dst]
      exact g.noOverlap ok (r := codeRegion 232 k) (by simp [readLoans]) (by omega) hj
    have path := byteStep (resume := k.resume) pc (fun j hj => g.away (by omega : 4*j < 232))
      h.img h.live (by rw [h.src]; exact h.read i hi)
      (by rw [h.dst,writePermUnchanged h.perm]; exact wr i hi) apart
    rw [h.src,h.dst] at path
    let u := afterByte k.entry s
    have writeMem : u.mem = s.mem.write8 (reg s 2) (s.mem.read8 (reg s 1)) := rfl
    have write : Writes (atOffset k.output (122+i)) [UInt8.ofBitVec (s.mem.read8 (atOffset k.hash i))]
        s.mem.read8 u.mem.read8 := by
      rw [writeMem,h.src,h.dst]
      apply Writes.one
      · simp [Memory.write8,Memory.read8]
      · intro q no
        simp [Memory.write8,Memory.read8,no]
    have cnt := h.count
    have more : Copying k initial u (i+1) := by
      refine ⟨?_,h.live,?_,?_,?_,?_,extendPart g ok i hi h.data write,?_,?_⟩
      · change site k.entry (if reg s 4 = 1 then 54 else 50) = _
        have iff₁ : reg s 4 = 1 ↔ i+1 = 32 := by
          rw [← BitVec.toNat_inj]
          change (reg s 4).toNat = 1 ↔ _
          omega
        simp only [iff₁]
      · rw [writeMem]
        exact preserveImage h.img apart _
      · change reg s 1 + 1 = _
        rw [h.src]
        exact offset_add k.hash i 1
      · change reg s 2 + 1 = _
        rw [h.dst]
        exact offset_add k.output (122+i) 1
      · change (reg s 4 - 1#64).toNat + _ = _
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        omega
      · rw [writeMem]
        exact (funext (permUnchanged _ _ _)).trans h.perm
      · intro j hj
        rw [writeMem]
        exact readPermPreserved _ _ _ _ _ (h.read j hj)
    obtain ⟨t,tail,kept,result⟩ := ih _ (by omega) more
    refine ⟨t,?_,(byteFrame _ _).trans kept,result⟩
    rw [loop,events,List.map_append]
    exact path.join tail

end Quic.CvPut.ARM64
