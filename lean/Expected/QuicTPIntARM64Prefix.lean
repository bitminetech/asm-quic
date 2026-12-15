import Expected.QuicTPIntARM64
import Requirements.QuicVlenARM64

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

def ptr (s : State) (i : BitVec 5) : Word := s.readReg64 (.gpr i)

def stackBase (s : State) : Word := s.sp - 176

def saveBase (s : State) : Word := s.sp - 96

def widthBase (base : Word) : Word := base - 0x5370

def apart (a : Word) (n : Nat) (b : Word) (m : Nat) : Prop :=
  ∀ i < n, ∀ j < m, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

structure PrefixEntry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  widthImage : Quic.Vlen.ARM64.HasImage (widthBase base) s.mem
  pc : s.pc = base
  live : s.status = .Running
  stackAligned : s.sp.toNat % 16 = 0
  stackExtent : 176 ≤ s.sp.toNat
  codeStack : apart base 400 (stackBase s) 176
  widthStack : apart (widthBase base) 76 (stackBase s) 176
  inputStack : ∀ i : Fin 3, apart (ptr s (BitVec.ofNat 5 i.val)) 8 (stackBase s) 176
  idReadable : s.mem.canRead (ptr s 0) 8 = true
  valueReadable : s.mem.canRead (ptr s 1) 8 = true
  capacityReadable : s.mem.canRead (ptr s 2) 8 = true
  valueAligned : (ptr s 1).toNat % 8 = 0
  valueExtent : (ptr s 1).toNat + 8 ≤ 2 ^ 64
  valueBound : (s.mem.read64 (ptr s 1)).toNat < 2 ^ 62
  vlenExtent : (widthBase base).toNat + 76 ≤ 2 ^ 64
  stackWritable : ∀ i : Fin 22, s.mem.canWrite (stackBase s + BitVec.ofNat 64 (8 * i.val)) 8 = true

def saveWords (s : State) : List (Word × Word) :=
  [(saveBase s, ptr s 29), (saveBase s + 8, ptr s 30), (saveBase s + 16, ptr s 19),
   (saveBase s + 24, ptr s 20), (saveBase s + 32, ptr s 21), (saveBase s + 40, ptr s 22),
   (saveBase s + 48, ptr s 23), (saveBase s + 56, ptr s 24), (saveBase s + 64, ptr s 25),
   (saveBase s + 72, ptr s 26), (saveBase s + 80, ptr s 27), (saveBase s + 88, ptr s 28)]

def writeWords (m : Memory) (stores : List (Word × Word)) : Memory :=
  stores.foldl (fun m (a, v) => m.write64 a v) m

def prefixTrace (base : Word) (s : State) : List Observation :=
  [⟨addr base 0, [], [(saveBase s, 16)]⟩, ⟨addr base 1, [], []⟩,
   ⟨addr base 2, [], [(saveBase s + 16, 16)]⟩, ⟨addr base 3, [], [(saveBase s + 32, 16)]⟩,
   ⟨addr base 4, [], [(saveBase s + 48, 16)]⟩, ⟨addr base 5, [], [(saveBase s + 64, 16)]⟩,
   ⟨addr base 6, [], [(saveBase s + 80, 16)]⟩, ⟨addr base 7, [], []⟩,
   ⟨addr base 8, [(ptr s 0, 8)], []⟩, ⟨addr base 9, [(ptr s 1, 8)], []⟩,
   ⟨addr base 10, [(ptr s 2, 8)], []⟩, ⟨addr base 11, [], []⟩,
   ⟨addr base 12, [], []⟩, ⟨addr base 13, [], []⟩, ⟨addr base 14, [], []⟩]

def PrefixExpected : Prop :=
  ∀ base s, PrefixEntry base s →
    ∃ t, Fetched base s (prefixTrace base s) t ∧
      Quic.Vlen.ARM64.Entry (widthBase base) t ∧
      t.mem = writeWords s.mem (saveWords s) ∧ t.sp = stackBase s ∧
      ptr t 0 = ptr s 1 ∧ ptr t 1 = stackBase s + 24 ∧ ptr t 30 = addr base 15 ∧
      ptr t 18 = ptr s 18 ∧ ptr t 19 = s.mem.read64 (ptr s 1) ∧ ptr t 20 = s.mem.read64 (ptr s 0) ∧
      ptr t 21 = s.mem.read64 (ptr s 2) ∧ ptr t 22 = ptr s 3

def ThroughWidthExpected : Prop :=
  ∀ (base : Word) (s : State) (entry : PrefixEntry base s),
    ∃ (initial ret : State) (trace : List Quic.Vlen.ARM64.Observation),
      Fetched base s (prefixTrace base s) initial ∧
      Quic.Vlen.ARM64.final (widthBase base) initial = some (ret, trace) ∧
      ret.mem = (writeWords s.mem (saveWords s)).write64 (stackBase s + 24)
        (BitVec.ofNat 64 (Quic.Vlen.width (UInt64.ofBitVec (s.mem.read64 (ptr s 1))) entry.valueBound)) ∧
      ptr ret 0 = 0 ∧ ret.pc = addr base 15 ∧ ret.sp = stackBase s ∧ ret.status = .Running ∧
      ptr ret 18 = ptr s 18 ∧ ptr ret 19 = s.mem.read64 (ptr s 1) ∧ ptr ret 20 = s.mem.read64 (ptr s 0) ∧
      ptr ret 21 = s.mem.read64 (ptr s 2) ∧ ptr ret 22 = ptr s 3 ∧
      Quic.Vlen.ARM64.Entry (widthBase base) initial ∧
      ptr initial 0 = ptr s 1 ∧ ptr initial 1 = stackBase s + 24 ∧
      ptr initial 30 = addr base 15 ∧ initial.mem.read64 (ptr initial 0) = s.mem.read64 (ptr s 1)

end Quic.TPInt.ARM64
