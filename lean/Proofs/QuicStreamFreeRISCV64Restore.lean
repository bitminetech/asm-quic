import Proofs.QuicStreamFreeRISCV64Clear
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
variable {m : Bytes}

structure Done (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  pc : s.regs.get? .PC = some (buffers a).ret
  status : machine.status s = StreamFree.status
  abi : machine.abi a.caller a s

theorem restore_word (e : Loaded load a) (c : Control a m s)
    (i : Nat) (hi : i < (saved a).length) :
    let v := frameBase (buffers a) + BitVec.ofNat 64 (8 * i)
    canRead (buffers a) v 8 ∧ mappedBytes (mapping a s) v 8 = (saved a)[i]! := by
  have r := spill_scope e i hi
  have fit : 8 * i + 8 ≤ 144 := by change i < 13 at hi; omega
  have perm := frame_cell e fit (by omega)
  exact ⟨⟨.inr rfl,perm.aligned,.inr (.inr r)⟩,
    (mappedWord (a := a) (s := s) perm.fit rfl).trans (c.spill i hi)⟩

theorem initial_reg (e : Loaded load a) (j : Register) [Inhabited (RegisterType j)]
    (mem : j ∈ [.x2,.x8,.x9,.x10,.x11,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]) :
    a.initial.regs.get? j = some (reg a.initial j) := by
  have known := e.registers j mem
  unfold reg
  cases h : a.initial.regs.get? j <;> simp_all

theorem restore_step (e : Loaded load a) (c : Control a m s)
    {off i n : Nat} (h : At (a := a) load t off) (site : off ∈ rvSites)
    (hi : i < (saved a).length) (known : ValidReg n)
    (sp : HasWord t 2 (frameBase (buffers a))) (mem : t.mem = s.mem)
    (imm : BitVec 12) (addr : sign_extend (m := 64) imm = BitVec.ofNat 64 (8 * i))
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) =
      .LOAD (imm,r 2,r (BitVec.ofNat 5 n),false,8))
    (savedReg : a.initial.regs.get? (xreg n) = some (word n (saved a)[i]!)) :
    let next := regStep load.actualEntry off t n (saved a)[i]!
    Runs a [observe (address load.actualEntry off) off t] t next ∧
      At (a := a) load next (off + instructionWidth off) ∧ HasWord next n (saved a)[i]! := by
  let v := frameBase (buffers a) + BitVec.ofNat 64 (8 * i)
  have fit := (restore_word e c i hi).1
  have value : mappedBytes (mapping a t) v 8 = (saved a)[i]! := by
    have same : mapping a t = mapping a s := by unfold mapping mappedRead; rw [mem]
    rw [same]
    exact (restore_word e c i hi).2
  have run := one_load8 e h site (src := 2) (dst := n)
    (.inr (validReg _ (by decide))) known _ sp imm encoding v (by rw [addr]) fit
    (.inr (by rw [value]; exact savedReg))
  dsimp only at run
  rw [value] at run
  exact ⟨run.1,run.2,word_set known _⟩

theorem restored (e : Loaded load a) (c : Control a m s) (mem : t.mem = s.mem)
    (f : CallFrame a t) (pc : t.regs.get? .PC = some (continuation load))
    (status : HasWord t 10 0) (sp : HasWord t 2 (buffers a).sp)
    (lr : HasWord t 1 (reg a.initial .x1))
    (r18 : HasWord t 18 (reg a.initial .x18)) (r19 : HasWord t 19 (reg a.initial .x19))
    (r20 : HasWord t 20 (reg a.initial .x20)) (r25 : HasWord t 25 (reg a.initial .x25)) :
    Done a m t := by
  have same := bytes_mem_congr (a := a) (s := t) (t := s) mem
  have ret : reg a.initial .x1 = continuation load := by simp [reg,e.returning]
  have link : a.initial.regs.get? .x1 = some (reg a.initial .x1) := by rw [ret]; exact e.returning
  have done : t.regs.get? .PC = some (buffers a).ret := by
    change _ = some (reg a.initial .x1)
    rw [ret,pc]
  refine ⟨c.frame.mem f mem.symm,by rw [same]; exact c.view,done,reg10 status,
    by rw [e.caller]; exact pc,?_,f.ram,f.retains⟩
  intro j no
  by_cases h : duringCall j
  · rcases h with h|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (no h).elim
    · exact link.trans (word_seen lr (by decide)).symm
    · exact (initial_reg e .x2 (by decide)).trans (word_seen sp (by decide)).symm
    · exact (initial_reg e .x18 (by decide)).trans (word_seen r18 (by decide)).symm
    · exact (initial_reg e .x19 (by decide)).trans (word_seen r19 (by decide)).symm
    · exact (initial_reg e .x20 (by decide)).trans (word_seen r20 (by decide)).symm
    · exact (initial_reg e .x25 (by decide)).trans (word_seen r25 (by decide)).symm
  · exact f.regs j h

end Quic.StreamFree.RISCV64
