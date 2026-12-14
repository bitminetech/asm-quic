import Proofs.QuicCvPutX86_64Walk

namespace Quic.CvPut.X86_64
open X86 Quic.Baseline

private theorem addOffset (base : Address) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a+b) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem offset_eq {p : Address} {i j : Nat} (hi : i < 2^64) (hj : j < 2^64)
    (h : p + BitVec.ofNat 64 i = p + BitVec.ofNat 64 j) : i = j := by
  have eq := congrArg (fun x : Address => x-p) h
  simp only [BitVec.add_comm p, BitVec.add_sub_cancel] at eq
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg BitVec.toNat eq

private theorem writeN_at (m : Mem) (p v : Address) {n i : Nat} (fit : n ≤ 2^64) (hi : i < n) :
    (m.writeN p v n).read (p + BitVec.ofNat 64 i) =
      (v >>> (8*i)).setWidth 8 := by
  induction n generalizing m p v i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Mem.writeN, Nat.mul_zero, BitVec.ushiftRight_zero]
      rw [BitVec.add_zero]
      change ((m.write p (v.setWidth 8)).writeN (p+1#64) (v >>> 8) n).read p = v.setWidth 8
      rw [writeOther]
      · exact Mem.read_write_same _ _ _
      · intro j hj eq
        have a : p + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 (1+j) := by
          calc
            _ = p := BitVec.add_zero _
            _ = p+1#64+BitVec.ofNat 64 j := eq
            _ = _ := addOffset p 1 j
        have no := offset_eq (by omega : 0 < 2^64) (by omega : 1+j < 2^64) a
        omega
    | succ i =>
      simp only [Mem.writeN]
      rw [show p + BitVec.ofNat 64 (i+1) = p+1#64+BitVec.ofNat 64 i by
        rw [Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]]
      have point := ih (m.write p (v.setWidth 8)) (p+1#64) (v >>> 8) (i := i) (by omega) (by omega)
      change ((m.write p (v.setWidth 8)).writeN (p+1#64) (v >>> 8) n).read
        (p+1#64+BitVec.ofNat 64 i) = _
      rw [point]
      have hshift : (v >>> 8) >>> (8*i) = v >>> (8*(i+1)) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm]
      rw [hshift]

theorem wordWrites (m : Mem) (a v : Address) (sz : Size) :
    Writes a (octets v sz.bytes) m.read (m.writeSize sz a v).read := by
  constructor
  · intro i hi
    simp only [octets, List.length_map,List.length_range] at hi
    simp only [octets,List.getElem_map,List.getElem_range]
    exact writeN_at m a v (n := sz.bytes) (by cases sz <;> decide) hi
  · intro q h
    simp only [octets,List.length_map,List.length_range] at h
    exact writeOther _ _ _ _ _ h

set_option maxRecDepth 15000
set_option maxHeartbeats 2200000

def putWords (m : Mem) (a : Val) (off : Nat) : List Word → Mem
  | [] => m
  | v :: vs => putWords (m.writeSize .q (atOffset a off) v) a (off+8) vs

theorem wordCount (vs : List Word) : (vs.flatMap (octets · 8)).length = vs.length*8 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    simp [octets,Nat.add_mul,Nat.add_comm]

theorem putWritten (m : Mem) (a : Val) (off : Nat) (vs : List Word) (bound : vs.length ≤ 14) :
    Writes (atOffset a off) (vs.flatMap (octets · 8)) m.read (putWords m a off vs).read := by
  induction vs generalizing m off with
  | nil => exact Writes.empty
  | cons v vs ih =>
    have tail := ih (m.writeSize .q (atOffset a off) v) (off+8) (by simp at bound; omega)
    rw [List.flatMap_cons,putWords]
    refine (wordWrites m (atOffset a off) v .q).cat tail ?_ ?_
    · rw [offset_add]; rfl
    · rw [wordCount]
      simp only [octets,List.length_map,List.length_range,Size.bytes]
      simp at bound
      omega

def headWords := (fixedWords false).take 11
def tailWords (server : Bool) := (fixedWords server).drop 11
def firstMem (m : Mem) (out : Val) := putWords m out 8 headWords
def lastMem (m : Mem) (out : Val) (server : Bool) :=
  (putWords m out 96 (tailWords server)).writeSize .w (atOffset out 120) 121

theorem prefixWritten (m : Mem) (out : Val) (server : Bool) :
    Writes (atOffset out 8) (header server) m.read (lastMem (firstMem m out) out server).read := by
  have f := putWritten m out 8 headWords (by decide)
  have g := putWritten (firstMem m out) out 96 (tailWords server) (by cases server <;> decide)
  have j := wordWrites (putWords (firstMem m out) out 96 (tailWords server)) (atOffset out 120) 121 .w
  have h := f.cat g (by rw [offset_add]; rfl) (by cases server <;> decide +kernel)
  have full := h.cat j (by rw [offset_add]; cases server <;> rfl) (by cases server <;> decide +kernel)
  cases server <;> exact full

theorem rolePreserved (m : Mem) (out role : Val)
    (apart : ∀ j < 8, ∀ i < 88, atOffset role j ≠ atOffset (atOffset out 8) i) :
    (firstMem m out).readSize .q role = m.readSize .q role := by
  have same (i : Nat) (hi : i < 8) : (firstMem m out).read (atOffset role i) = m.read (atOffset role i) :=
    (putWritten m out 8 headWords (by decide)).2 _ (apart i hi)
  have aux (i n : Nat) (fit : i+n ≤ 8) :
      (firstMem m out).readN (atOffset role i) n = m.readN (atOffset role i) n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      simp only [Mem.readN,same i (by omega)]
      rw [show atOffset role i + 1 = atOffset role (i+1) by simp [atOffset,BitVec.ofNat_add,BitVec.add_assoc]]
      rw [ih _ (by omega)]
  simpa [atOffset] using aux 0 8 (by decide)

end Quic.CvPut.X86_64
