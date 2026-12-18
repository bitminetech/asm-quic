import Proofs.QuicCertExtsX86Identify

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



variable {d : Target} {i start : Nat} {critical : Bool}

theorem byteOffset (b : Buffers) (i j : Nat) :
    inputAt b i + BitVec.ofNat 64 j = inputAt b (i+j) := by
  unfold inputAt;rw [BitVec.ofNat_add,BitVec.add_assoc]

theorem firstHostTest (m : Mem) (addr : Address) (f : Flags) :
    Cc.ne.eval (Flags.sub .b (m.readSize .b addr) (Value.trunc .b 43) f) =
      decide (UInt8.ofBitVec (m.read addr) ≠ 43) := by
  simp [Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,
    Mem.readSize,Mem.readN,Size.bytes]
  generalize m.read addr = x
  revert x
  decide +kernel

def firstHostLog (b : Buffers) (d : Target) : List Event :=
  [⟨b.entry + 716,5,[(.read,inputAt b d.pos,1)]⟩,
   ⟨b.entry + 721,2,[]⟩]

theorem firstHostScope (e : Loaded load a) {d : Target} (fit : d.pos < a.b.extent) :
    Scoped os.profile a.b (firstHostLog a.b d) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 716) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b d.pos,1) from .inr (.inl (g.windowRead fit))))) ?_
  refine Scoped.cons (g.observed (d := 721) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem firstHost (e : Loaded load a) {x : UInt8} (c : Posted a s 716 d i start critical)
    (data : Sample a.b (original a) d.pos x) :
    ∃ t, Runs a (firstHostLog a.b d) s t ∧ bytes t.mem = bytes s.mem ∧
      Posted a t (if x ≠ 43 then 753 else 723) d i start critical := by
  have h := c.ready.active
  have p := h.atPC
  let u171 := op42803c132b s
  have r170 := site170 e p
  have p171 : At a u171 721 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have ptr : s.regs.rbx+s.regs.r10 = inputAt a.b d.pos := by
    rw [c.ready.base,c.first];rfl
  have q := site171 e p171
  have flag : Cc.ne.eval u171.flags = decide (x ≠ 43) := by
    unfold u171 op42803c132b
    dsimp only
    rw [ptr,firstHostTest,sourceByte e data h.bank]
  let dest := a.b.entry + BitVec.ofNat 64 (if x ≠ 43 then 753 else 723)
  let u := {u171 with rip := dest}
  have jump : op751e u171 = u := by
    unfold op751e u dest
    rw [flag,p171.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 721#64 + 2 + 30 = a.b.entry + BitVec.ofNat 64 753 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 753 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r170.append (q)
  simp only [observe,p.pc,p171.pc,List.cons_append,List.nil_append] at path
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,Scale.toVal,
    show ∀ x : Address, x * 1 = x from fun _ => BitVec.mul_one _,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,ptr] at path
  have live : Live a u (if x ≠ 43 then 753 else 723) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  exact ⟨u,path,rfl,⟨⟨live,c.ready.base,c.ready.pos,c.ready.stop,c.ready.table⟩,c.limit,c.first,c.widthWord,c.packedWord,c.criticalWord,c.lo,c.hi⟩⟩

theorem secondHostTest (m : Mem) (addr : Address) (f : Flags) :
    Cc.ne.eval (Flags.sub .b (m.readSize .b addr) (Value.trunc .b 6) f) =
      decide (UInt8.ofBitVec (m.read addr) ≠ 6) := by
  simp [Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,
    Mem.readSize,Mem.readN,Size.bytes]
  generalize m.read addr = x
  revert x
  decide +kernel

def secondHostLog (b : Buffers) (d : Target) : List Event :=
  [⟨b.entry + 723,6,[(.read,inputAt b (d.pos+1),1)]⟩,
   ⟨b.entry + 729,2,[]⟩]

theorem secondHostScope (e : Loaded load a) {d : Target} (fit : (d.pos+1) < a.b.extent) :
    Scoped os.profile a.b (secondHostLog a.b d) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 723) (w := 6) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b (d.pos+1),1) from .inr (.inl (g.windowRead fit))))) ?_
  refine Scoped.cons (g.observed (d := 729) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem secondHost (e : Loaded load a) {x : UInt8} (c : Posted a s 723 d i start critical)
    (data : Sample a.b (original a) (d.pos+1) x) :
    ∃ t, Runs a (secondHostLog a.b d) s t ∧ bytes t.mem = bytes s.mem ∧
      Posted a t (if x ≠ 6 then 753 else 731) d i start critical := by
  have h := c.ready.active
  have p := h.atPC
  have off : inputAt a.b d.pos + 1 = inputAt a.b (d.pos+1) := byteOffset _ _ 1
  let u173 := op42807c130106 s
  have r172 := site172 e p
  have p173 : At a u173 729 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 6 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have ptr : s.regs.rbx+s.regs.r10 = inputAt a.b d.pos := by
    rw [c.ready.base,c.first];rfl
  have q := site173 e p173
  have flag : Cc.ne.eval u173.flags = decide (x ≠ 6) := by
    unfold u173 op42807c130106
    dsimp only
    rw [ptr,off,secondHostTest,sourceByte e data h.bank]
  let dest := a.b.entry + BitVec.ofNat 64 (if x ≠ 6 then 753 else 731)
  let u := {u173 with rip := dest}
  have jump : op7516 u173 = u := by
    unfold op7516 u dest
    rw [flag,p173.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 729#64 + 2 + 22 = a.b.entry + BitVec.ofNat 64 753 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 753 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r172.append (q)
  simp only [observe,p.pc,p173.pc,List.cons_append,List.nil_append] at path
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,Scale.toVal,
    show ∀ x : Address, x * 1 = x from fun _ => BitVec.mul_one _,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,ptr,off] at path
  have live : Live a u (if x ≠ 6 then 753 else 731) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  exact ⟨u,path,rfl,⟨⟨live,c.ready.base,c.ready.pos,c.ready.stop,c.ready.table⟩,c.limit,c.first,c.widthWord,c.packedWord,c.criticalWord,c.lo,c.hi⟩⟩

end Quic.CertExts.X86_64
