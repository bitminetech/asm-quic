import Proofs.QuicCertExtsX86Byte

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



structure Fetched (a : Invocation os) (s : Cpu) (off pos width stop n cursor : Nat)
    (prev : UInt8) (acc : Address) (v : UInt8) : Prop where
  folding : Folding a s off pos width stop n cursor prev acc
  octet : s.regs.r10 = v.toBitVec.setWidth 64

def fetchLog (b : Buffers) (cursor : Nat) : List Event :=
  [⟨b.entry + 341,5,[(.read,inputAt b cursor,1)]⟩]

theorem fetchScope (e : Loaded load a) {cursor : Nat} (fit : cursor < a.b.extent) :
    Scoped os.profile a.b (fetchLog a.b cursor) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 341) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b cursor,1) from .inr (.inl (g.windowRead fit))))) ?_
  exact Scoped.empty

variable {pos width stop n cursor : Nat} {prev v : UInt8} {acc : Address}

theorem fetchByte (e : Loaded load a) (c : Folding a s 341 pos width stop n cursor prev acc)
    (sample : Sample a.b (original a) cursor v) :
    ∃ t, Runs a (fetchLog a.b cursor) s t ∧ bytes t.mem = bytes s.mem ∧
      Fetched a t 346 pos width stop n cursor prev acc v := by
  have b := c.measured.ready
  have h := b.active
  have p := h.atPC
  have ptr : s.regs.rbx+s.regs.rax = inputAt a.b cursor := by rw [b.base,c.index];rfl
  let u83 := op4c0fb61403 s
  have r82 := site82 e p
  have p83 : At a u83 346 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r82
  simp only [observe,p.pc] at run
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,Scale.toVal,show ∀ x : Address, x * 1 = x from fun _ => BitVec.mul_one _,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,ptr] at run
  have live : Live a u83 346 := ⟨p83,h.stack,h.bank,h.ambient,h.out⟩
  refine ⟨u83,run,rfl,⟨⟨⟨live,c.measured.ready.base,c.measured.ready.pos,c.measured.ready.stop,c.measured.ready.table⟩,c.measured.limit,c.measured.first,c.measured.widthWord⟩,c.index,c.prior,c.packedWord,c.firstReg,c.sizeReg⟩,?_⟩
  change Value.trunc .b (s.mem.readSize .b (s.regs.rbx+s.regs.rax)) = _
  rw [ptr]
  have eq := sourceByte e sample h.bank
  simp [Mem.readSize,Mem.readN,Value.trunc,Size.mask,eq]
  exact (show ∀ b : BitVec 8, (b.setWidth 64 &&& 255#64) = b.setWidth 64 by decide +kernel) _

end Quic.CertExts.X86_64
