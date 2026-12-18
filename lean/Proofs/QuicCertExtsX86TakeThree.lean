import Proofs.QuicCertExtsX86SaveByte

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
variable {x y z : UInt8}

structure Triple (a : Invocation os) (s : Cpu) (d : Target) (i : Nat) (x y z : UInt8) : Prop where
  ready : Ready a s 784 i (d.count+1)
  limit : s.regs.r13 = BitVec.ofNat 64 d.stop
  widthWord : s.regs.r11 = 3#64
  first : s.regs.rax = x.toBitVec.setWidth 64
  second : s.regs.rcx = y.toBitVec.setWidth 64
  third : s.regs.rdx = z.toBitVec.setWidth 64

def takeThreeLog (b : Buffers) (d : Target) : List Event :=
  [⟨b.entry + 767,3,[]⟩,
   ⟨b.entry + 770,4,[(.read,inputAt b (d.pos+0),1)]⟩,
   ⟨b.entry + 774,5,[(.read,inputAt b (d.pos+1),1)]⟩,
   ⟨b.entry + 779,5,[(.read,inputAt b (d.pos+2),1)]⟩]

theorem takeThreeScope (e : Loaded load a) {d : Target} (fit : d.pos+3 ≤ a.b.extent) :
    Scoped os.profile a.b (takeThreeLog a.b d) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 767) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 770) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b (d.pos+0),1) from .inr (.inl (g.windowRead (i := d.pos+0) (by omega)))))) ?_
  refine Scoped.cons (g.observed (d := 774) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b (d.pos+1),1) from .inr (.inl (g.windowRead (i := d.pos+1) (by omega)))))) ?_
  refine Scoped.cons (g.observed (d := 779) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b (d.pos+2),1) from .inr (.inl (g.windowRead (i := d.pos+2) (by omega)))))) ?_
  exact Scoped.empty

theorem takeThree (e : Loaded load a) (c : Posted a s 767 d i start critical)
    (size : d.width = 3) (data : Series a.b (original a) d.pos [x,y,z]) :
    ∃ t, Runs a (takeThreeLog a.b d) s t ∧ bytes t.mem = bytes s.mem ∧ Triple a t d i x y z := by
  have h := c.ready.active
  have b := c.ready
  have wd := c.widthWord
  rw [size] at wd
  have v0 : Sample a.b (original a) (d.pos+0) x := data.point 0 (by simp)
  have v1 : Sample a.b (original a) (d.pos+1) y := data.point 1 (by simp)
  have v2 : Sample a.b (original a) (d.pos+2) z := data.point 2 (by simp)
  have p := h.atPC
  let u184 := op4901da s
  have r183 := site183 e p
  have p184 : At a u184 770 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have ptr : u184.regs.r10 = inputAt a.b d.pos := by
    change s.regs.r10+s.regs.rbx = _
    rw [b.base,c.first,BitVec.add_comm];rfl
  have ptr0 : u184.regs.r10 = inputAt a.b (d.pos+0) := ptr
  let u185 := op490fb602 u184
  have r184 := site184 e p184
  have p185 : At a u185 774 := by
    refine ⟨?_,p184.live,p184.frame⟩
    change u184.rip + 4 = _
    rw [p184.pc,BitVec.add_assoc]
    rfl
  have ptr1 : u185.regs.r10+1 = inputAt a.b (d.pos+1) := by
    have eq : u185.regs.r10 = inputAt a.b d.pos := ptr
    rw [eq];exact byteOffset _ _ 1
  let u186 := op490fb64a01 u185
  have r185 := site185 e p185
  have p186 : At a u186 779 := by
    refine ⟨?_,p185.live,p185.frame⟩
    change u185.rip + 5 = _
    rw [p185.pc,BitVec.add_assoc]
    rfl
  have ptr2 : u186.regs.r10+2 = inputAt a.b (d.pos+2) := by
    have eq : u186.regs.r10 = inputAt a.b d.pos := ptr
    rw [eq];exact byteOffset _ _ 2
  let u187 := op490fb65202 u186
  have r186 := site186 e p186
  have p187 : At a u187 784 := by
    refine ⟨?_,p186.live,p186.frame⟩
    change u186.rip + 5 = _
    rw [p186.pc,BitVec.add_assoc]
    rfl
  have path := r183.append (r184.append (r185.append (r186)))
  simp only [observe,p.pc,p184.pc,p185.pc,p186.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,
    Bool.false_eq_true,if_false,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,
    ptr0,ptr1,ptr2,List.cons_append,List.nil_append] at path
  have live : Live a u187 784 := ⟨p187,h.stack,h.bank,h.ambient,h.out⟩
  refine ⟨u187,path,rfl,⟨live,b.base,b.pos,b.stop,b.table⟩,c.limit,wd,?_,?_,?_⟩
  · change Value.trunc .b (u184.mem.readSize .b (u184.regs.r10)) = _
    rw [ptr0];exact readInputByte (s := u184) e v0 h.bank
  · change Value.trunc .b (u185.mem.readSize .b (u185.regs.r10+1)) = _
    rw [ptr1];exact readInputByte (s := u185) e v1 h.bank
  · change Value.trunc .b (u186.mem.readSize .b (u186.regs.r10+2)) = _
    rw [ptr2];exact readInputByte (s := u186) e v2 h.bank

end Quic.CertExts.X86_64
