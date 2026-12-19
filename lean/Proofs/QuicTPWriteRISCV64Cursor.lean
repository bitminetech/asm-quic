import Proofs.QuicTPWriteRISCV64Integer

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

structure Carry (a : Invocation) (t : RAMMachine) : Prop where
  config : HasWord t 8 a.b.config
  connection : HasWord t 9 a.b.connection
  answer : HasWord t 18 a.b.answer

theorem Carry.next (h : Carry a s)
    (keep : ∀ j ∈ [Register.x8,.x9,.x18], t.regs.get? j = s.regs.get? j) : Carry a t :=
  ⟨(keep .x8 (by simp)).trans h.config,(keep .x9 (by simp)).trans h.connection,
    (keep .x18 (by simp)).trans h.answer⟩

structure Cursor (l : Load .linuxRV) (a : Invocation) (m : Bytes) (xs : List UInt8) (i : Nat) (t : RAMMachine) : Prop where
  pc : At (a := a) l t i
  data : Appended .linuxRV a.b m (bytes a t) 0 xs
  carry : Carry a t
  dst : HasWord t 10 (dest a.b xs.length)
  sp : HasWord t 2 (a.b.fp .linuxRV)

theorem Cursor.run (h : Cursor l a m xs (putBegin k) s)
    (e : Loaded l a) (z : Environment a)
    (id : HasWord s 11 (BitVec.ofNat 64 key.val)) (val : HasWord s 12 (BitVec.ofNat 64 v.val))
    (fit : xs.length + (TPInt.encode key v).length ≤ 88) :
    ∃ t es, Route engine .linuxRV a.b (children a) es s t ∧ IntegerTrace a k key v xs.length es ∧
      Cursor l a m (xs ++ TPInt.encode key v) (moveBase (integerIndex k) + 18) t := by
  obtain ⟨t,es,run,r,c⟩ := integer (key := key) (v := v) e z h.pc h.sp id val h.dst
    h.data.room fit
  have data := c.data
  rw [← Nat.zero_add xs.length] at data
  refine ⟨t,es,run,r,c.pc,h.data.append data,h.carry.next c.kept,?_,c.sp⟩
  rw [List.length_append]
  exact c.dst

end Quic.TPWrite.RISCV64
