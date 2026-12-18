import Proofs.QuicCertExtsX86Compare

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



variable {d : Target} {j old len k : Nat} {x y : UInt8}

def pairBytesLog (b : Buffers) (d : Target) (old k : Nat) : List Event :=
  [⟨b.entry + 442,5,[(.read,inputAt b (old+k),1)]⟩,
   ⟨b.entry + 447,5,[(.read,inputAt b (d.pos+k),1)]⟩]

theorem pairBytesScope (e : Loaded load a) {d : Target} {old k : Nat} (lft : old+k < a.b.extent) (rgt : d.pos+k < a.b.extent) :
    Scoped os.profile a.b (pairBytesLog a.b d old k) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 442) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b (old+k),1) from .inr (.inl (g.windowRead lft))))) ?_
  refine Scoped.cons (g.observed (d := 447) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b (d.pos+k),1) from .inr (.inl (g.windowRead rgt))))) ?_
  exact Scoped.empty

theorem readInputByte (e : Loaded load a) {i : Nat} {v : UInt8}
    (sample : Sample a.b (original a) i v) (bank : Bank a (bytes s.mem)) :
    Value.trunc .b (s.mem.readSize .b (inputAt a.b i)) = v.toBitVec.setWidth 64 := by
  have eq := sourceByte e sample bank
  simp [Mem.readSize,Mem.readN,Value.trunc,Size.mask,eq]
  exact (show ∀ b : BitVec 8, (b.setWidth 64 &&& 255#64) = b.setWidth 64 by decide +kernel) _

theorem pairBytes (e : Loaded load a) (c : Comparing a s 442 d j old k)
    (lft : Sample a.b (original a) (old+k) x) (rgt : Sample a.b (original a) (d.pos+k) y) :
    ∃ t, Runs a (pairBytesLog a.b d old k) s t ∧ bytes t.mem = bytes s.mem ∧
      Compared a t 452 d j old k x y := by
  have look := c.search.lookup
  have key := look.key
  have h := key.measured.ready.active
  have plus (i : Nat) : inputAt a.b i + BitVec.ofNat 64 k = inputAt a.b (i+k) := by
    unfold inputAt;rw [BitVec.ofNat_add,BitVec.add_assoc]
  have p := h.atPC
  have left : s.regs.rcx+s.regs.rsi = inputAt a.b (old+k) := by rw [c.left,c.index,plus]
  have right : s.regs.rdx+s.regs.rsi = inputAt a.b (d.pos+k) := by rw [c.right,c.index,plus]
  let u108 := op4c0fb61431 s
  have r107 := site107 e p
  have p108 : At a u108 447 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have second : u108.regs.rdx+u108.regs.rsi = inputAt a.b (d.pos+k) := right
  let u109 := op4c0fb61c32 u108
  have r108 := site108 e p108
  have p109 : At a u109 452 := by
    refine ⟨?_,p108.live,p108.frame⟩
    change u108.rip + 5 = _
    rw [p108.pc,BitVec.add_assoc]
    rfl
  have run := r107.append (r108)
  simp only [observe,p.pc,p108.pc,List.cons_append,List.nil_append] at run
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,Scale.toVal,
    show ∀ x : Address, x * 1 = x from fun _ => BitVec.mul_one _,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,left,second] at run
  have live : Live a u109 452 := ⟨p109,h.stack,h.bank,h.ambient,h.out⟩
  have held : Lookup a u109 452 d :=
    ⟨⟨⟨⟨live,key.measured.ready.base,key.measured.ready.pos,key.measured.ready.stop,key.measured.ready.table⟩,key.measured.limit,key.measured.first,key.measured.widthWord⟩,key.packedWord⟩,look.firstReg,look.sizeReg⟩
  refine ⟨_,run,rfl,⟨⟨held,c.search.index⟩,c.left,c.right,c.index⟩,?_,?_⟩
  · change Value.trunc .b (s.mem.readSize .b (s.regs.rcx+s.regs.rsi)) = _
    rw [left];exact readInputByte e lft h.bank
  · change Value.trunc .b (s.mem.readSize .b (s.regs.rdx+s.regs.rsi)) = _
    rw [right];exact readInputByte e rgt h.bank

end Quic.CertExts.X86_64
