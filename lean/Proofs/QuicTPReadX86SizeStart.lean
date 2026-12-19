import Proofs.QuicTPReadX86AcceptedTag
import Proofs.QuicTPReadTemporary

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending} {next id : Address}

set_option linter.unusedSimpArgs false
private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

def sizeMove0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax},rip := s.rip+3}

theorem sizeMovePath0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 249) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rax),3⟩] s (sizeMove0 s) := by
  apply wrapperAt e.geometry (size os _) 249 ⟨.mov .q (.reg .rdi) (.reg .rax),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar sizeMove0
  all_goals try rfl

def sizeMove1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r13},rip := s.rip+3}

theorem sizeMovePath1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 252) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .r13),3⟩] s (sizeMove1 s) := by
  apply wrapperAt e.geometry (size os _) 252 ⟨.mov .q (.reg .rsi) (.reg .r13),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar sizeMove1
  all_goals try rfl

def sizeSkip (s : Cpu) : Cpu := {s with rip := s.rip+6}

theorem sizeSkipPath (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 238) (skip : Cc.e.eval s.flags = false) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 1197,6⟩] s (sizeSkip s) := by
  apply wrapperAt e.geometry (size os _) 238 ⟨.jcc .e 1197,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar sizeSkip
  all_goals try rfl

def sizeSave (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rdx,rip := s.rip+5}

theorem sizeSavePath (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 244) :
    Path engine os.profile a.b
      [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rdx),5⟩] s (sizeSave s) := by
  apply wrapperAt e.geometry (size os _) 244 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rdx),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar sizeSave
  all_goals try rfl

def sizeMoves (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+235,3,[]⟩,⟨b.entry+238,6,[]⟩,⟨b.entry+244,5,[(.write,cell p b 8,8)]⟩,
   ⟨b.entry+249,3,[]⟩,⟨b.entry+252,3,[]⟩]

theorem nonzeroTest {x : Address} (nz : x ≠ 0) (af : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q x af f) = false := by
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,allOnes]
  exact nz

theorem sizeStart (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 235 cur wire q) (src : s.regs.rax = next) (tag : s.regs.rdx = id)
    (nz : next ≠ 0) :
    ∃ t, Route engine os.profile a.b c ((sizeMoves os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 255 cur wire q ∧ t.regs.rdi = next ∧ t.regs.rsi = a.b.stop ∧
      wordAt (bytes t.mem) (cell os.profile a.b 8) = id := by
  let u := reject6 s
  let v := sizeSkip u
  let w := sizeSave v
  let y := sizeMove0 w
  let t := sizeMove1 y
  have p1 : u.rip = a.b.entry + 238 := by
    change s.rip+3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have p2 : v.rip = a.b.entry + 244 := by
    change u.rip+6 = _
    rw [p1,BitVec.add_assoc];rfl
  have p3 : w.rip = a.b.entry + 249 := by
    change v.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have p4 : y.rip = a.b.entry + 252 := by
    change w.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have p5 : t.rip = a.b.entry + 255 := by
    change y.rip+3 = _
    rw [p4,BitVec.add_assoc];rfl
  have skip : Cc.e.eval u.flags = false :=
    nonzeroTest (x := s.regs.rax) (by rw [src];exact nz) s.undefBit.1 s.flags
  have ok : writes os.profile a.b (cell os.profile a.b 8) 8 :=
    .inr (e.geometry.frameWord (by cases os <;> decide) (by decide))
  have sp : v.regs.rsp = a.b.fp os.profile := h.sp
  have dst : v.regs.rsp + 8 = cell os.profile a.b 8 := by rw [sp];rfl
  obtain ⟨fw,store⟩ := store_at e (s := v) (t := w) (h.frame.sameMem rfl) (w := id) ok
    (by rw [← dst,← tag];rfl)
  change bytes w.mem = Quic.StreamFree.Registered.written (bytes s.mem) (cell os.profile a.b 8) id at store
  obtain ⟨mem,read⟩ := h.mem.spill e.geometry (by cases os <;> decide) (by decide)
    (by intro i hi;simp [saved] at hi;omega) store
  have path : Path engine os.profile a.b (sizeMoves os.profile a.b) s t := by
    have steps := (rejectStep6 e h.frame h.live h.pc).append
      ((sizeSkipPath (s := u) e (h.frame.sameMem rfl) h.live p1 skip).append
      ((sizeSavePath (s := v) e (h.frame.sameMem rfl) h.live p2).append
      ((sizeMovePath0 (s := w) e fw h.live p3).append
      (sizeMovePath1 (s := y) e (fw.sameMem rfl) h.live p4))))
    simpa [observe,Size.bytes,Ea.addr,Ea.offset,Regs.get,h.pc,p1,p2,p3,p4,sp,cell,sizeMoves] using steps
  have scope : Scoped os.profile a.b (sizeMoves os.profile a.b) := by
    refine Scoped.cons (e.geometry.observed (d := 235) (by rw [size os];decide) (by decide)
      noAccess) ?_
    refine Scoped.cons (e.geometry.observed (d := 238) (by rw [size os];decide) (by decide)
      noAccess) ?_
    refine Scoped.cons (e.geometry.observed (d := 244) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.write,cell os.profile a.b 8,8)) ok)) ?_
    refine Scoped.cons (e.geometry.observed (d := 249) (by rw [size os];decide) (by decide)
      noAccess) ?_
    refine Scoped.cons (e.geometry.observed (d := 252) (by rw [size os];decide) (by decide)
      noAccess) ?_
    exact .empty
  exact ⟨t,.block path scope,⟨fw.sameMem rfl,h.live,p5,h.sp,h.conn,h.cursor,h.stop,
    h.stage,h.df,h.ambient,mem⟩,src,h.stop,read⟩

end Quic.TPRead.X86_64
