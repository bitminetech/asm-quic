import Proofs.QuicStreamNewRISCV64Gen

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

structure Building (a : Invocation) (i n : Nat) (s : RAMMachine) (off : Nat) : Prop where
  ok : i < a.input.layout.count
  control : Control a (partialState false a.input.layout (original a) (request a) i n) s
  pc : s.regs.get? .PC = some (address (buffers a).entry off)
  conn : HasWord s 9 (ptr (buffers a) a.input.layout.base.conn)
  slot : HasWord s 20 (ptr (buffers a) (a.input.layout.base.slot i))

theorem Building.before (k : Building a i n s off) {d w : Nat}
    (lo : d + w ≤ a.input.layout.base.conn + 2192) :
    readLE (partialState false a.input.layout (original a) (request a) i n) d w = readLE (original a) d w :=
  partial_read false (p := buffers a) a.input.input.bounds _ _ _ _ lo

theorem start_fields (e : Loaded load a) (ok : i < a.input.layout.count) (k : Located a s i) :
    ∃ t, Runs a (connEvents (buffers a)) s t ∧ Building a i 0 t 88 ∧
      HasWord t 8 ((buffers a).offset) ∧
      mappedBytes (mapping a t) (outputCell (buffers a)) 8 = BitVec.ofNat 64 a.input.layout.owner := by
  obtain ⟨t,r,c,pc,result,conn,req,slot⟩ :=
    lookup_conn e k.control k.pc k.offset k.conn k.req k.slot (ready_conn (p := buffers a) a.input i)
  exact ⟨t,r,⟨ok,c,pc,conn,slot⟩,req,result⟩

theorem reg20 {v : Address} (h : HasWord s 20 v) : reg s .x20 = v := by
  change s.regs.get? .x20 = some v at h
  simp [reg,h]

theorem reg9 {v : Address} (h : HasWord s 9 v) : reg s .x9 = v := by
  change s.regs.get? .x9 = some v at h
  simp [reg,h]

theorem reg31 {v : Address} (h : HasWord s 31 v) : reg s .x31 = v := by
  change s.regs.get? .x31 = some v at h
  simp [reg,h]

theorem Building.aligned (k : Building a i n s off) :
    a.input.layout.base.slot i % 8 = 0 :=
  (a.input.input.bounds.slot_fit k.ok).2.2

theorem connAligned (a : Invocation) : a.input.layout.base.conn % 8 = 0 := by
  unfold StreamFree.Layout.conn ConnAt.slotOffset ConnAt.tableOffset ConnAt.stride
  omega

end Quic.StreamNew.RISCV64
