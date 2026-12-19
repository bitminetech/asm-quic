import Proofs.QuicCryptoOutX86CopyTest
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 950000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def copyByteLog (p : Buffers) (x : Input) (i : Nat) : List Event :=
  [⟨p.entry + 208, 6, [(.read, cursor p.msg i,1)]⟩,
   ⟨p.entry + 214, 4, [(.write, cursor (buffer p x) i,1)]⟩,
   ⟨p.entry + 218, 4, []⟩,
   ⟨p.entry + 222, 2, []⟩]

theorem copyByteScope (e : Loaded load a) (go : a.x.Proceed) {i : Nat} (hi : i < a.x.request.count) :
    Scoped os.profile a.b (copyByteLog a.b a.x i) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  have w := e.input.window go
  refine Scoped.cons (g.observed (d := 208) (w := 6) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, cursor a.b.msg i,1) from (.inr (.inl (w.sourceAt g hi).1))))) ?_
  refine Scoped.cons (g.observed (d := 214) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, cursor (buffer a.b a.x) i,1) from (.inl (w.byte g hi).1)))) ?_
  refine Scoped.cons (g.observed (d := 218) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 222) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem copyByte (e : Loaded load a) {i : Nat} (c : Loop a s 208 i)
    (hi : i < a.x.request.count) :
    ∃ z, Runs a (copyByteLog a.b a.x i) s z ∧ Loop a z 203 (i+1) := by
  have g := e.geometry
  have w := e.input.window c.good
  have src := (w.sourceAt g hi).1
  have hit := w.hit g hi
  have h := c.base
  have p := h.here
  have val := e.input.sourceByte g c.good hi p.frame.outside
  let u52 := op4d0fb6440500 s
  have r51 := site51 e p
  have p52 : At a u52 214 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 6 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have dest : u52.regs.rdi = buffer a.b a.x := c.dest
  have index : u52.regs.rax = BitVec.ofNat 64 i := c.index
  let u53 := op44880407 u52
  have r52 := site52 e p52
  have stored : u53.mem = s.mem.writeSize .b (cursor (buffer a.b a.x) i)
      ((a.x.msg i).toBitVec.setWidth 64) := by
    have value : s.mem.read (cursor a.b.msg i) = (a.x.msg i).toBitVec := by
      rw [←val]
      exact congrArg UInt8.toBitVec (Quic.StreamAdvance.X86_64.bytes_address s.mem (cursor a.b.msg i)).symm
    change s.mem.writeSize .b (s.regs.rdi+s.regs.rax)
      (Value.trunc .b (Value.trunc .b (s.mem.readSize .b (s.regs.r13+s.regs.rax)))) = _
    rw [c.dest,c.index,c.msg]
    unfold cursor at value ⊢
    simp [Mem.readSize,Mem.readN,Value.trunc,Size.mask,value]
    have trim : ∀ b : BitVec 8, (b.setWidth 64 &&& 255#64) = b.setWidth 64 := by decide +kernel
    rw [trim,trim]
  have byte : ByteWrite (bytes s.mem) (bytes u53.mem) (cursor (buffer a.b a.x) i) (a.x.msg i) := by
    rw [stored]
    simpa using byteWrite s.mem (cursor (buffer a.b a.x) i) ((a.x.msg i).toBitVec.setWidth 64)
  have p53 : At a u53 218 := by
    refine ⟨?_,p.live,p.frame.extend ?_⟩
    · change u52.rip + 4 = _
      rw [p52.pc,BitVec.add_assoc];rfl
    · rw [stored];exact byteFrame _ hit _
  let u54 := op4883c001 u53
  have r53 := site53 e p53
  have p54 : At a u54 222 := by
    refine ⟨?_,p53.live,p53.frame⟩
    change u53.rip + 4 = _
    rw [p53.pc,BitVec.add_assoc]
    rfl
  let u55 := opebeb u54
  have r54 := site54 e p54 (by
    rw [p54.pc]
    have eq : (buffers a).entry + 222#64 + 2 + (-21) = a.b.entry + BitVec.ofNat 64 203 := by
      change a.b.entry + 222#64 + 2 + (-21) = _;bv_omega
    rw [eq];exact canonicalSite e 203 (by decide))
  have run := r51.append (r52.append (r53.append (r54)))
  simp only [observe,p.pc,p52.pc,p53.pc,p54.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,
    c.msg,c.index,dest,index,Scale.toVal,show ∀ x : Address, x * 1 = x from fun _ => BitVec.mul_one _,Bool.false_eq_true,if_false,List.cons_append,List.nil_append,
    show ∀ x : Address, x+0=x from fun _ => BitVec.add_zero _] at run
  have atHead : At a u55 203 := by
    refine ⟨?_,p.live,p53.frame⟩
    change u54.rip + 2 + (-21) = _
    rw [p54.pc]
    bv_omega
  have same := byte.bank hit g
  have bank := h.bank.keep (m := bytes u53.mem) (fun j hj => same _ (save_cell e j hj).read)
  refine ⟨u55,run,⟨atHead,h.sp,bank,h.ambient,h.r14,h.r15⟩,c.good,w.store g hi c.data byte,
    c.slot,c.msg,c.count,c.dest,c.total,?_⟩
  change s.regs.rax + 1 = _
  rw [c.index,BitVec.ofNat_add]
  rfl

end Quic.CryptoOut.X86_64
