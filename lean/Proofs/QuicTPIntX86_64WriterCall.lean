import Expected.QuicTPIntX86_64WriterCall
import Proofs.QuicTPIntX86_64WriterSetup
import Proofs.QuicTPIntX86_64Width
import Proofs.QuicVputX86_64

namespace Quic.TPInt.X86_64

open X86
open Quic.Baseline (Region)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private theorem addNat (base : Val) (i j : Nat) :
    address (address base i) j = address base (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem readApart (m : Mem) (sp : Val) (idx other : Nat) (val : Val)
    (sep : idx+8 ≤ other ∨ other+8 ≤ idx) (high : idx+8 ≤ 112 ∧ other+8 ≤ 112) :
    (m.writeSize .q (address sp other) val).readSize .q (address sp idx) =
      m.readSize .q (address sp idx) := by
  apply Mem.readN_congr
  intro i hi
  apply writeOutside
  intro j hj
  change i < 8 at hi
  change j < 8 at hj
  change address (address sp idx) i ≠ address (address sp other) j
  rw [addNat, addNat]
  intro eq
  have off : BitVec.ofNat 64 (idx+i) = BitVec.ofNat 64 (other+j) := BitVec.add_right_inj sp |>.mp eq
  have n := congrArg BitVec.toNat off
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at n
  omega

private theorem slots (m : Mem) (sp value dest resume : Val) :
    let saved := writerSetupMem m sp value dest resume
    saved.readSize .q (sp+64) = value ∧ saved.readSize .q (sp+72) = 8 ∧
    saved.readSize .q (sp - 8) = resume := by
  let frame := sp - 8
  have a : sp+64 = address frame 72 := by unfold frame address; bv_omega
  have b : sp+72 = address frame 80 := by unfold frame address; bv_omega
  have c : sp+96 = address frame 104 := by unfold frame address; bv_omega
  have z : sp - 8 = address frame 0 := by unfold frame address; bv_omega
  dsimp only [writerSetupMem, writeWords, List.foldl]
  rw [a,b,c,z]
  refine ⟨?_, ?_, read_write_word _ _ _⟩
  · rw [readApart _ _ 72 0 _ (by omega) (by omega),
        readApart _ _ 72 104 _ (by omega) (by omega),
        readApart _ _ 72 80 _ (by omega) (by omega), read_write_word]
  · rw [readApart _ _ 80 0 _ (by omega) (by omega),
        readApart _ _ 80 104 _ (by omega) (by omega), read_write_word]

theorem writer_slots (m : Mem) (sp value dest resume : Val) :
    let saved := writerSetupMem m sp value dest resume
    saved.readSize .q (sp+64) = value ∧ saved.readSize .q (sp+72) = 8 ∧
    saved.readSize .q (sp - 8) = resume := slots m sp value dest resume

private theorem retainsWriter (base : Val) (stage : Fin 3) (s : Cpu) (e : WriterCallEntry base stage s) :
    Quic.Vput.X86_64.memoryImage (writerBase base)
      (writerSetupMem s.mem s.regs.rsp s.regs.rsi s.regs.rdi (address base (writerSetupOffset stage+39))) =
      Quic.Vput.X86_64.bytes := by
  rw [← e.writerImage]
  unfold Quic.Vput.X86_64.memoryImage
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  apply foldOutside
  intro p hp j hj
  let frame := s.regs.rsp - 8
  have atSlot (off : Nat) (small : off+8 ≤ 112) (slot : p.1 = address frame off) :
      address (writerBase base) i ≠ address p.1 j := by
    rw [slot,addNat]
    exact e.writerStack i (List.mem_range.mp hi) (off+j) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h
  · exact atSlot 72 (by decide) (by rw [h]; unfold frame address; bv_omega)
  · exact atSlot 80 (by decide) (by rw [h]; unfold frame address; bv_omega)
  · exact atSlot 104 (by decide) (by rw [h]; unfold frame address; bv_omega)
  · exact atSlot 0 (by decide) (by rw [h]; unfold frame address; bv_omega)

theorem writer_call_equal : WriterCallExpected := by
  intro base stage s e
  dsimp only
  obtain ⟨a, ranSetup, state⟩ :=
    writer_setup_equal base stage s e.pc e.live e.image e.codeStack e.targetCanonical
  subst a
  let sp := s.regs.rsp
  let resume := address base (writerSetupOffset stage+39)
  let saved := writerSetupMem s.mem sp s.regs.rsi s.regs.rdi resume
  let initial := { s with
    regs := {s.regs with rdi := sp+64, rsi := sp+72, rdx := sp+80, rsp := sp - 8}
    rip := writerBase base
    mem := saved }
  have ⟨value, available, link⟩ := slots s.mem sp s.regs.rsi s.regs.rdi resume
  have sv := e.stackValid
  have lower := e.noUnderflow
  have align := e.aligned
  have sa (n : Nat) (bound : n ≤ 96) : (sp+BitVec.ofNat 64 n).toNat = sp.toNat+n := by
    change s.regs.rsp.toNat+104 ≤ 2^64 at sv
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega)]
    apply Nat.mod_eq_of_lt
    change s.regs.rsp.toNat+n < 2^64
    omega
  have sr : (sp - 8).toNat = sp.toNat-8 := by
    change 8 ≤ sp.toNat at lower
    rw [BitVec.toNat_sub]
    change (2^64-8 + sp.toNat) % 2^64 = sp.toNat-8
    have hz := sp.isLt
    omega
  have inputNat : initial.regs.rdi.toNat = sp.toNat+64 := sa 64 (by decide)
  have availableNat : initial.regs.rsi.toNat = sp.toNat+72 := sa 72 (by decide)
  have outputNat : initial.regs.rdx.toNat = sp.toNat+80 := sa 80 (by decide)
  have stackNat : initial.regs.rsp.toNat = sp.toNat-8 := sr
  have pre : Quic.Vput.X86_64.Entry (writerBase base) initial := by
    change 8 ≤ sp.toNat at lower
    change sp.toNat+104 ≤ 2^64 at sv
    change sp.toNat % 16 = 0 at align
    refine ⟨e.live,rfl,retainsWriter base stage s e,?_,?_,?_,?_,e.writerValid,?_,?_,?_,
      e.writerOutput,?_,?_,?_,?_,?_,e.writerCanonical,?_⟩
    · change initial.regs.rdi.toNat + 8 ≤ 2^64
      omega
    · change initial.regs.rsi.toNat + 8 ≤ 2^64
      omega
    · change initial.regs.rdx.toNat + 16 ≤ 2^64
      omega
    · change initial.regs.rsp.toNat + 8 ≤ 2^64
      omega
    · intro p hp ho
      change initial.regs.rdi.toNat ≤ p.toNat ∧ p.toNat < initial.regs.rdi.toNat+8 at hp
      change initial.regs.rdx.toNat ≤ p.toNat ∧ p.toNat < initial.regs.rdx.toNat+16 at ho
      omega
    · intro p hp ho
      change initial.regs.rsi.toNat ≤ p.toNat ∧ p.toNat < initial.regs.rsi.toNat+8 at hp
      change initial.regs.rdx.toNat ≤ p.toNat ∧ p.toNat < initial.regs.rdx.toNat+16 at ho
      omega
    · intro p hp ho
      change initial.regs.rsp.toNat ≤ p.toNat ∧ p.toNat < initial.regs.rsp.toNat+8 at hp
      change initial.regs.rdx.toNat ≤ p.toNat ∧ p.toNat < initial.regs.rdx.toNat+16 at ho
      omega
    · omega
    · omega
    · omega
    · omega
    · change (saved.readSize .q (sp+64)).toNat < 2^62
      rw [value]
      exact e.valueBound
    · change canonical (saved.readSize .q (sp - 8)) = true
      rw [link]
      exact e.resumeCanonical
  obtain ⟨⟨ret,trace⟩, ran⟩ := Option.isSome_iff_exists.mp
    (Quic.Vput.X86_64.equal.sufficientCapacity (writerBase base) initial pre)
  have result := Quic.Vput.X86_64.equal.referenceOutput _ _ pre _ _ ran
  have rc := Quic.Vput.X86_64.equal.callingConvention _ _ pre _ _ ran
  have frame := Quic.Vput.X86_64.equal.memoryBounds _ _ pre _ _ ran
  have gotValue : Quic.Vput.X86_64.value initial = s.regs.rsi := value
  have gotAvailable : Quic.Vput.X86_64.available initial = 8 := available
  have gotReturn : initial.mem.readSize .q initial.regs.rsp = resume := link
  have resultOk : ∀ v a (bound : v.toNat < 2^62), v = s.regs.rsi → a = 8 →
      Quic.Vput.result (UInt64.ofBitVec v) (UInt64.ofBitVec a) bound =
        .ok (Quic.Vput.encode (UInt64.ofBitVec s.regs.rsi) e.valueBound) := by
    intro v a bound h k
    subst v a
    have width : Quic.Vlen.width (UInt64.ofBitVec s.regs.rsi) bound ≤ 8 := by
      unfold Quic.Vlen.width EthLib.Networking.Quic.Varint.minWidth
      repeat first | split | decide
    unfold Quic.Vput.result
    have enough : ¬ (UInt64.ofBitVec 8).toNat < Quic.Vlen.width (UInt64.ofBitVec s.regs.rsi) bound :=
      Nat.not_lt_of_ge width
    rw [if_neg enough]
  rw [resultOk _ _ pre.valueBound gotValue gotAvailable] at result
  obtain ⟨status, length, wire⟩ := result
  obtain ⟨pc,live,regs⟩ := rc
  refine ⟨initial,ret,trace,ranSetup,⟨pre,ran⟩,pc.trans gotReturn,live,?_,length,wire,?_⟩
  · have pop : initial.regs.rsp+8 = sp := by change sp - 8+8 = sp; bv_omega
    rw [regs, status, pop]
  · intro a outside
    apply frame a
    rw [gotValue]
    exact outside

end Quic.TPInt.X86_64
