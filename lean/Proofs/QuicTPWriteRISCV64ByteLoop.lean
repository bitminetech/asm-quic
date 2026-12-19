import Proofs.QuicTPWriteRISCV64ByteStep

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
variable {j : Fin 4} {v : ByteLoopData} {keep : Nat → Prop} {n : Nat}

structure ByteProgress (a : Invocation) (j : Fin 4) (v : ByteLoopData)
    (keep : Nat → Prop) (s : RAMMachine) (n : Nat) (u : RAMMachine) : Prop where
  frame : PlatformFrame a u
  pc : u.regs.get? .PC = some (bytePC (a.b.child .integer) j 0)
  dst : u.regs.get? .x10 = some (v.dst + BitVec.ofNat 64 n)
  src : u.regs.get? .x11 = some (v.src + BitVec.ofNat 64 n)
  count : u.regs.get? .x12 = some (BitVec.ofNat 64 (v.wire.length - n))
  agree : ∀ p, keep p → u.mem[p]? = s.mem[p]?

structure ByteLoans (a : Invocation) (v : ByteLoopData) (keep : Nat → Prop) (s : RAMMachine) : Prop where
  bounded : v.wire.length ≤ 24
  data : ∀ n < v.wire.length,
    let q := byteLoopData v n
    canRead a.b q.src 1 ∧ canWrite a.b q.dst 1 ∧ q.physical = a.physical q.dst ∧
    (∀ p, keep p → p ≠ q.physical.toNat) ∧
    ∀ t : RAMMachine, (∀ p, keep p → t.mem[p]? = s.mem[p]?) → mappedRead a.physical t q.src = q.byte

theorem ByteProgress.ready (h : ByteProgress a j v keep s n t) (lease : ByteLoans a v keep s)
    (more : n < v.wire.length) : ByteReady a j t (byteLoopData v n) := by
  obtain ⟨read,write,phys,apart,contents⟩ := lease.data n more
  refine ⟨h.frame,h.pc,h.dst,h.src,h.count,?_,read,write,phys,contents t h.agree⟩
  have lim := lease.bounded
  change (BitVec.ofNat 64 (v.wire.length - n)) ≠ 0
  intro bad; have val := congrArg BitVec.toNat bad; rw [BitVec.toNat_ofNat] at val; change (v.wire.length - n) % 2^64 = 0 at val
  omega

theorem ByteProgress.step (h : ByteProgress a j v keep s n t) (lease : ByteLoans a v keep s)
    (e : Loaded l a) (z : Environment a) (more : n < v.wire.length) :
    ByteProgress a j v keep s (n+1)
      (byteState t (a.b.child .integer) j (byteLoopData v n) 7) := by
  let q := byteLoopData v n
  have ready := h.ready lease more
  obtain ⟨_,pc,dst,src,count,mem,regs⟩ := copy_byte_equal _ _ _ _ (ready.entryConditions e z)
  have ptr (x : Address) : x + BitVec.ofNat 64 n + 1 =
      x + BitVec.ofNat 64 (n+1) := by
    rw [BitVec.add_assoc,show (1 : Address) = BitVec.ofNat 64 1 from rfl,← BitVec.ofNat_add]
  have dec : BitVec.ofNat 64 (v.wire.length - n) - 1 =
      BitVec.ofNat 64 (v.wire.length - (n+1)) := by
    have decomp : (v.wire.length - n) = (v.wire.length - (n+1)) + 1 := by omega
    rw [decomp,BitVec.ofNat_add,show BitVec.ofNat 64 1 = (1 : Address) from rfl,
      BitVec.add_sub_cancel]
  refine ⟨ready.states e 7,pc,dst.trans (congrArg some (ptr _)),src.trans (congrArg some (ptr _)),
    count.trans (congrArg some dec),?_⟩
  · intro p hp
    have apart := (lease.data n more).2.2.2.1 p hp
    rw [mem,patchRAM_outside _ _ _ _ apart,h.agree _ hp]

theorem ByteProgress.advance (start : ByteProgress a j v keep s 0 s) (lease : ByteLoans a v keep s)
    (e : Loaded l a) (z : Environment a) (n : Nat) (hn : n ≤ v.wire.length) :
    ByteProgress a j v keep s n (byteLoopState s (a.b.child .integer) j v n) := by
  induction n with
  | zero => exact start
  | succ n ih => exact (ih (by omega)).step lease e z (by omega)

theorem ByteProgress.entry (start : ByteProgress a j v keep s 0 s) (lease : ByteLoans a v keep s)
    (e : Loaded l a) (z : Environment a) : ByteLoopEntry s (a.b.child .integer) j v := by
  refine ⟨fun n hn => ((start.advance lease e z n (Nat.le_of_lt hn)).ready lease hn).entryConditions e z,?_⟩
  have last := start.advance lease e z _ (Nat.le_refl _)
  apply last.frame.byteExit e z last.pc
  · simpa using last.count

end Quic.TPWrite.RISCV64
