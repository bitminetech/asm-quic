import Proofs.QuicTPWriteRISCV64WordStep

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
variable {j : Fin 4} {v : WordLoopData} {keep : Nat → Prop} {n : Nat}

structure WordProgress (a : Invocation) (j : Fin 4) (v : WordLoopData)
    (keep : Nat → Prop) (s : RAMMachine) (n : Nat) (u : RAMMachine) : Prop where
  frame : PlatformFrame a u
  pc : u.regs.get? .PC = some (wordPC (a.b.child .integer) j 0)
  dst : u.regs.get? .x10 = some (v.dst + BitVec.ofNat 64 (8 * n))
  src : u.regs.get? .x11 = some (v.src + BitVec.ofNat 64 (8 * n))
  count : u.regs.get? .x12 = some (BitVec.ofNat 64 (8 * (v.chunks.length - n) + v.tail))
  limit : u.regs.get? .x14 = some 8
  agree : ∀ p, keep p → u.mem[p]? = s.mem[p]?

structure WordLoans (a : Invocation) (v : WordLoopData) (keep : Nat → Prop) (s : RAMMachine) : Prop where
  bounded : v.chunks.length ≤ 24
  short : v.tail < 8
  data : ∀ n < v.chunks.length,
    let q := wordLoopData v n
    LocalWord a.b q.src ∧ LocalWord a.b q.dst ∧ q.physical = a.physical q.dst ∧
    (∀ p, keep p → ∀ b < 8, p ≠ (q.physical+BitVec.ofNat 64 b).toNat) ∧
    ∀ t : RAMMachine, (∀ p, keep p → t.mem[p]? = s.mem[p]?) → arguments a t q.src = q.word

theorem WordProgress.ready (h : WordProgress a j v keep s n t) (lease : WordLoans a v keep s)
    (more : n < v.chunks.length) : WordReady a j t (wordLoopData v n) := by
  obtain ⟨read,write,phys,apart,contents⟩ := lease.data n more
  refine ⟨h.frame,h.pc,h.dst,h.src,h.count,h.limit,?_,read,write,phys,contents t h.agree⟩
  have lim := lease.bounded
  have short := lease.short
  change 8 ≤ (BitVec.ofNat 64 (8 * (v.chunks.length - n) + v.tail)).toNat
  rw [BitVec.toNat_ofNat]
  omega

theorem WordProgress.step (h : WordProgress a j v keep s n t) (lease : WordLoans a v keep s)
    (e : Loaded l a) (z : Environment a) (more : n < v.chunks.length) :
    WordProgress a j v keep s (n+1)
      (wordState t (a.b.child .integer) j (wordLoopData v n) 7) := by
  let q := wordLoopData v n
  have ready := h.ready lease more
  obtain ⟨_,pc,dst,src,count,mem,regs⟩ := copy_word_equal _ _ _ _ (ready.entryConditions e z)
  have ptr (x : Address) : x + BitVec.ofNat 64 (8 * n) + 8 =
      x + BitVec.ofNat 64 (8 * (n+1)) := by
    rw [BitVec.add_assoc,show (8 : Address) = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
    rw [Nat.mul_add,Nat.mul_one]
  have dec : BitVec.ofNat 64 (8 * (v.chunks.length - n) + v.tail) - 8 =
      BitVec.ofNat 64 (8 * (v.chunks.length - (n+1)) + v.tail) := by
    have decomp : (8 * (v.chunks.length - n) + v.tail) = (8 * (v.chunks.length - (n+1)) + v.tail) + 8 := by omega
    rw [decomp,BitVec.ofNat_add,show BitVec.ofNat 64 8 = (8 : Address) from rfl,
      BitVec.add_sub_cancel]
  refine ⟨ready.states e 7,pc,dst.trans (congrArg some (ptr _)),src.trans (congrArg some (ptr _)),
    count.trans (congrArg some dec),?_, ?_⟩
  · exact (regs .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.limit
  · intro p hp
    have apart := (lease.data n more).2.2.2.1 p hp
    rw [mem,patchWord_outside _ _ _ _ apart,h.agree _ hp]

theorem WordProgress.advance (start : WordProgress a j v keep s 0 s) (lease : WordLoans a v keep s)
    (e : Loaded l a) (z : Environment a) (n : Nat) (hn : n ≤ v.chunks.length) :
    WordProgress a j v keep s n (wordLoopState s (a.b.child .integer) j v n) := by
  induction n with
  | zero => exact start
  | succ n ih => exact (ih (by omega)).step lease e z (by omega)

theorem WordProgress.entry (start : WordProgress a j v keep s 0 s) (lease : WordLoans a v keep s)
    (e : Loaded l a) (z : Environment a) : WordLoopEntry s (a.b.child .integer) j v := by
  refine ⟨fun n hn => ((start.advance lease e z n (Nat.le_of_lt hn)).ready lease hn).entryConditions e z,?_⟩
  have last := start.advance lease e z _ (Nat.le_refl _)
  apply last.frame.wordExit e z last.pc
  · simpa using last.count
  · exact last.limit
  · have := lease.short
    rw [BitVec.toNat_ofNat]
    omega

end Quic.TPWrite.RISCV64
