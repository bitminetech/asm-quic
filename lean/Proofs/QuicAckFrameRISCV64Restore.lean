import Expected.QuicAckFrameRISCV64ABI
import Proofs.QuicAckFrameRISCV64Ranges

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


structure Epilogue (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : bytes a s = m
  spill : Saved a (bytes a s)
  sp : HasWord s 2 (frameBase (buffers a))

variable {m : Bytes}

theorem Epilogue.atPC (c : Epilogue a m s) (e : Loaded l a) {off : Nat}
    (pc : s.regs.get? .PC = some (address (buffers a).entry off)) : At (a := a) l s off :=
  ⟨by rwa [← e.entry], c.frame.1⟩



structure Done (code : Address) (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : bytes a s = m
  pc : s.regs.get? .PC = some (buffers a).ret
  status : (reg s .x10) = code
  exactStatus : HasWord s 10 code
  abi : restores a s

theorem restore_word (e : Loaded l a) (c : Epilogue a m s)
    (i : Nat) (hi : i < (saved a).length) :
    let v := frameBase (buffers a) + BitVec.ofNat 64 (8 * i)
    canRead (buffers a) v 8 ∧ mappedBytes (mapping a s) v 8 = (saved a)[i]! := by
  have r := (save_cell e i hi).read
  have perm := save_cell e i hi
  exact ⟨⟨.inr (.inr (.inr rfl)),perm.aligned,.inr (.inr (.inr r))⟩,
    (mappedWord (a := a) (s := s) perm.fit rfl).trans (c.spill i hi)⟩

theorem restore_step (e : Loaded l a) (c : Epilogue a m s)
    {off i n : Nat} (h : At (a := a) l t off) (site : off ∈ rvSites)
    (hi : i < (saved a).length) (known : ValidReg n)
    (sp : HasWord t 2 (frameBase (buffers a))) (mem : t.mem = s.mem)
    (imm : BitVec 12) (addr : sign_extend (m := 64) imm = BitVec.ofNat 64 (8 * i))
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) =
      .LOAD (imm,r 2,r (BitVec.ofNat 5 n),false,8))
    (savedReg : a.initial.regs.get? (xreg n) = some (word n (saved a)[i]!)) :
    let next := regStep l.actualEntry off t n (saved a)[i]!
    Runs a [observe (address l.actualEntry off) off t] t next ∧
      At (a := a) l next (off + instructionWidth off) ∧ HasWord next n (saved a)[i]! := by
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

theorem restored {code : Address} (e : Loaded l a) (c : Epilogue a m s) (mem : t.mem = s.mem)
    (f : CallFrame a t) (pc : t.regs.get? .PC = some (continuation l))
    (status : HasWord t 10 code) (sp : HasWord t 2 (buffers a).sp)
    (lr : HasWord t 1 (reg a.initial .x1))
    (r9 : HasWord t 9 (reg a.initial .x9))
    (r18 : HasWord t 18 (reg a.initial .x18))
    (r19 : HasWord t 19 (reg a.initial .x19))
    (r20 : HasWord t 20 (reg a.initial .x20))
    (r21 : HasWord t 21 (reg a.initial .x21))
    (r22 : HasWord t 22 (reg a.initial .x22))
    (r8 : HasWord t 8 (reg a.initial .x8))
    (r23 : HasWord t 23 (reg a.initial .x23))
    (r24 : HasWord t 24 (reg a.initial .x24))
    : Done code a m t := by
  have same := bytes_mem_congr (a := a) (s := t) (t := s) mem
  have link : a.initial.regs.get? .x1 = some (reg a.initial .x1) := by simp [reg,e.returning]
  have done : t.regs.get? .PC = some (buffers a).ret := by
    unfold buffers
    rw [e.located.returning,pc]
  refine ⟨c.frame.mem f mem.symm,by rw [same];exact c.view,done,reg10 status,status,
    done,?_,f.ram,f.retains⟩
  intro j no
  by_cases h : duringCall j
  · simp only [duringCall,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (no h).elim
    · exact link.trans (word_seen lr (by decide)).symm
    · exact e.stack.trans (word_seen sp (by decide)).symm
    · exact (initial_reg e .x8 (by decide)).trans (word_seen r8 (by decide)).symm
    · exact (initial_reg e .x9 (by decide)).trans (word_seen r9 (by decide)).symm
    · exact (initial_reg e .x18 (by decide)).trans (word_seen r18 (by decide)).symm
    · exact (initial_reg e .x19 (by decide)).trans (word_seen r19 (by decide)).symm
    · exact (initial_reg e .x20 (by decide)).trans (word_seen r20 (by decide)).symm
    · exact (initial_reg e .x21 (by decide)).trans (word_seen r21 (by decide)).symm
    · exact (initial_reg e .x22 (by decide)).trans (word_seen r22 (by decide)).symm
    · exact (initial_reg e .x23 (by decide)).trans (word_seen r23 (by decide)).symm
    · exact (initial_reg e .x24 (by decide)).trans (word_seen r24 (by decide)).symm
  · exact f.regs j h

end Quic.AckFrame.RISCV64
