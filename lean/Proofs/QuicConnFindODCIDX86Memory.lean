import Proofs.QuicConnFindODCIDX86Fetch

namespace Quic.ConnFindODCID.X86_64

open X86 Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (writeOutput_frame output_preserves_return allOnes carry)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {base target : Word} {m : Mem} {s u : Cpu} {b : Buffers} {i n : Nat}


theorem read_succ (m : Mem) (a : Val) (n : Nat) :
    reader.number m a (n+1) = (m.read a).toNat + 256 * reader.number m (a+1#64) n := by
  simp only [Read.number,Read.bytes,reader,ofLEList,Vector.toList_ofFn,List.ofFn_succ,
    List.foldr_cons,Fin.val_zero,Fin.val_succ,UInt8.toNat_ofBitVec,BitVec.ofNat_eq_ofNat,BitVec.add_zero,
    BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_comm (1#64)]
  all_goals first | rfl | (congr 3; funext j; simp [BitVec.add_assoc,BitVec.add_comm])

theorem readNat (m : Mem) (a : Val) (n : Nat) (limit : n ≤ 8) :
    reader.number m a n = (m.readN a n).toNat ∧ (m.readN a n).toNat < 256^n := by
  induction n generalizing a with
  | zero => simp [Read.number,Read.bytes,ofLEList,Mem.readN,Vector.toList_ofFn]
  | succ n ih =>
    have tail := ih (a+1#64) (by omega)
    have small : (m.read a).toNat < 2^8 := (m.read a).isLt
    have limit' : 256^(n+1) ≤ 2^64 := by
      calc
        256^(n+1) ≤ 256^8 := Nat.pow_le_pow_right (by decide) limit
        _ = 2^64 := by decide
    have sub : (m.readN (a+1#64) n).toNat * 2^8 + (m.read a).toNat < 256^(n+1) := by
      rw [Nat.pow_succ]
      omega
    have form :
        (m.readN a (n+1)).toNat = (m.readN (a+1#64) n).toNat * 2^8 + (m.read a).toNat := by
      change (((m.readN (a+1#64) n) <<< (8 : Nat)) ||| (m.read a).setWidth 64).toNat = _
      rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
      have fit : (m.readN (a+1#64) n).toNat * 2^8 < 2^64 :=
        Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_lt_of_le sub limit')
      rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt fit]
      rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq]
    constructor
    · rw [read_succ, tail.1, form]
      omega
    · rw [form]
      exact sub


theorem wordRead (m : Mem) (a : Val) : reader.word m a = m.readSize .q a :=
  BitVec.eq_of_toNat_eq ((sizeWord _ _ _).trans (readNat m a 8 (by decide)).1)

theorem dwordRead (m : Mem) (a : Val) :
    BitVec.ofNat 32 (reader.number m a 4) = (m.readSize .d a).setWidth 32 := by
  rw [(readNat m a 4 (by decide)).1]
  exact BitVec.ofNat_toNat 32 (m.readN a 4)

def classify (m : Mem) (b : Buffers) (a : Word) : Check :=
  if (m.readSize .d (a + 4)).setWidth 32 = 0 then .unused
  else if m.readSize .q (a + 16) = 0 then .client
  else if m.readSize .q (a + 8) ≠ 1 then .state
  else if m.readSize .q (a + 32) ≠ m.readSize .q b.socket then .socket
  else if m.readSize .q (a + 232) ≠ m.readSize .q b.cid then .length
  else if m.readSize .q (b.cid + 8) ≠ m.readSize .q (a + 240) then .id0
  else if m.readSize .q (b.cid + 16) ≠ m.readSize .q (a + 248) then .id1
  else if m.readSize .q (b.cid + 24) ≠ m.readSize .q (a + 256) then .id2
  else if m.readSize .q b.address ≠ m.readSize .q (a + 40) then .address0
  else if m.readSize .q (b.address + 8) ≠ m.readSize .q (a + 48) then .address1
  else if m.readSize .q (b.address + 16) ≠ m.readSize .q (a + 56) then .address2
  else if m.readSize .q (b.address + 24) ≠ m.readSize .q (a + 64) then .address3
  else .hit

theorem classify_eq (m : Mem) (b : Buffers) (a : Word) :
    check (reader.query m b) (reader.slot m a) = classify m b a := by
  rw [checkWords]
  simp only [compareWords,wordRead,dwordRead,classify]


structure Safe (u s : Cpu) : Prop where
  memory : s.mem = u.mem
  stack : s.regs.rsp = u.regs.rsp
  saved : nonvolatile s = nonvolatile u
  env : ambient s = ambient u
  output : s.regs.r9 = u.regs.r9

structure Inv (u : Cpu) (i n : Nat) (s : Cpu) : Prop extends Safe u s where
  cid : s.regs.rdi = u.regs.rdi
  socket : s.regs.rsi = u.mem.readSize .q u.regs.rsi
  address : s.regs.rdx = u.regs.rdx
  node : s.regs.rcx = u.regs.rcx
  length : s.regs.rax = u.mem.readSize .q u.regs.rdi
  count : s.regs.r8 = BitVec.ofNat 64 n
  slot : s.regs.r10 = slotAddress (buffers u) ConnAt.tableOffset i

def Cursor (base target : Word) (u : Cpu) (i n : Nat) (s : Cpu) :=
  Ready base target 43 s ∧ Inv u i n s

def Publish (base target : Word) (u : Cpu) (v : Word) (s : Cpu) :=
  Ready base target 195 s ∧ Safe u s ∧ s.regs.r10 = v

end Quic.ConnFindODCID.X86_64
