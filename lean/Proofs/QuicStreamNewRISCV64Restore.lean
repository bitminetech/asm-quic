import Proofs.QuicStreamNewRISCV64Push
import Proofs.QuicStreamNewProgress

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
variable {m : Bytes}

structure Done (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  pc : s.regs.get? .PC = some (buffers a).ret
  status : machine.status s = StreamNew.status a.input.layout (original a)
  exactStatus : HasWord s 10 (StreamNew.status a.input.layout (original a))
  abi : machine.abi a.caller a s

theorem restore_word (e : Loaded load a) (c : Control a m s)
    (i : Nat) (hi : i < (saved a).length) :
    let v := frameBase (buffers a) + BitVec.ofNat 64 (8 * i)
    canRead (buffers a) v 8 ∧ mappedBytes (mapping a s) v 8 = (saved a)[i]! := by
  have r := (save_cell e i hi).read
  have perm := save_cell e i hi
  exact ⟨⟨.inr rfl,perm.aligned,.inr (.inr r)⟩,
    (mappedWord (a := a) (s := s) perm.fit rfl).trans (c.spill i hi)⟩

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
    (status : HasWord t 10 (StreamNew.status a.input.layout (original a))) (sp : HasWord t 2 (buffers a).sp)
    (lr : HasWord t 1 (reg a.initial .x1))
    (r8 : HasWord t 8 (reg a.initial .x8))
    (r9 : HasWord t 9 (reg a.initial .x9))
    (r20 : HasWord t 20 (reg a.initial .x20)) (r25 : HasWord t 25 (reg a.initial .x25)) :
    Done a m t := by
  have same := bytes_mem_congr (a := a) (s := t) (t := s) mem
  have ret : reg a.initial .x1 = continuation load := by simp [reg,e.returning]
  have link : a.initial.regs.get? .x1 = some (reg a.initial .x1) := by rw [ret]; exact e.returning
  have done : t.regs.get? .PC = some (buffers a).ret := by
    change _ = some (reg a.initial .x1)
    rw [ret,pc]
  refine ⟨c.frame.mem f mem.symm,by rw [same]; exact c.view,done,reg10 status,status,
    by rw [e.caller]; exact pc,?_,f.ram,f.retains⟩
  intro j no
  by_cases h : duringCall j
  · rcases h with h|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (no h).elim
    · exact (initial_reg e .x8 (by decide)).trans (word_seen r8 (by decide)).symm
    · exact (initial_reg e .x9 (by decide)).trans (word_seen r9 (by decide)).symm
    · exact link.trans (word_seen lr (by decide)).symm
    · exact (initial_reg e .x2 (by decide)).trans (word_seen sp (by decide)).symm
    · exact (initial_reg e .x20 (by decide)).trans (word_seen r20 (by decide)).symm
    · exact (initial_reg e .x25 (by decide)).trans (word_seen r25 (by decide)).symm
  · exact f.regs j h

end Quic.StreamNew.RISCV64
