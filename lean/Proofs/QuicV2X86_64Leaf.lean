import Proofs.QuicV2X86_64Memory
import Proofs.QuicVgetX86_64Baseline

namespace Quic.V2.X86_64
open X86
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes)
open Quic.Vget.X86_64 (OS ambient)
open Registered (Public)

set_option maxHeartbeats 5800000
set_option maxRecDepth 9600
set_option linter.unusedSimpArgs false

open Quic.Vget (AlignedExtent)
open Quic.Vget.X86_64 (Entry expectedTrace input availablePtr output available selectedWidth referenceMemory)
variable {os : OS} {a : Call os} {s t : Cpu} {k : Public}

def putPair (k : Public) (m : Mem) (w v : Val) :=
  (m.writeSize .q (fp k+56) w).writeSize .q (fp k+64) v

structure Arguments (k : Public) (s : Cpu) (p c n : Val) : Prop where
  input : s.regs.rdi = p
  length : s.regs.rsi = c
  capacity : s.mem.readSize .q c = n
  wire : AlignedExtent p n.toNat
  size : AlignedExtent c 8
  inputSep : Apart (fp k+56) 16 p n.toNat
  sizeSep : Apart (fp k+56) 16 c 8
  inputCan : Canon p n.toNat
  sizeCan : Canon c 8

structure Enter (a : Call os) (s : Cpu) (link : Nat) : Prop where
  pc : s.rip = a.key.base-57968
  run : s.ms = none
  stable : ambient s = ambient a.s
  stack : s.regs.rsp = fp a.key
  ret : s.mem.readSize .q (fp a.key) = atOffset a.key.base link
  out : s.regs.rdx = fp a.key+56
  work : Work a s.mem
  fits : link < 219

theorem Enter.entry {p c n : Val} {link} (e : Enter a s link) (arg : Arguments a.key s p c n) :
    Entry (a.key.base-57968) s := by
  have g : Grants a.key := a.grants
  have eq : available s = n := by rw [available,availablePtr,arg.length,arg.capacity]
  have stack := e.stack
  have leaf := a.leaf
  constructor
  · rw [← leaf];exact e.work.decoder
  · exact e.pc
  · exact e.run
  · rw [stack];exact g.align
  · rw [← leaf];exact g.code
  · rw [eq,input,arg.input];exact arg.wire
  · rw [availablePtr,arg.length];exact arg.size
  · rw [output,e.out];exact g.scratch
  · rw [stack];exact g.slot
  · rw [output,e.out,← leaf]
    exact subApart (off := 56) g.frameLeaf (by decide)
  · rw [output,e.out,eq,input,arg.input];exact arg.inputSep
  · rw [output,e.out,availablePtr,arg.length];exact arg.sizeSep
  · rw [output,e.out,stack]
    have h := disjoint (fp a.key) 56 0 16 8 (by decide) (by decide) (by decide)
    simpa [relativeAddress] using h
  · rw [← leaf];exact g.decoder
  · rw [eq,input,arg.input];exact arg.inputCan
  · rw [availablePtr,arg.length];exact arg.sizeCan
  · rw [output,e.out]
    intro i hi
    have can := g.stack (56+i) (by omega)
    rw [← shift] at can
    exact can
  · rw [stack];exact fun i hi => g.stack i (by omega)
  · rw [stack,e.ret];exact g.body _ e.fits
  · exact (congrArg (fun x => x.2.2.2.2.2) e.stable).trans a.direction

structure Decoded (k : Public) (s t : Cpu) (p c n : Val) (w link : Nat) (bs : List UInt8) : Prop where
  route : Route k.base s (leafTrace k p c n w) [atOffset k.base link] t
  pc : t.rip = atOffset k.base link
  live : t.ms = none
  stable : ambient t = ambient s
  stack : t.regs.rsp = fp k+8
  rbx : t.regs.rbx = s.regs.rbx
  rbp : t.regs.rbp = s.regs.rbp
  r12 : t.regs.r12 = s.regs.r12
  r13 : t.regs.r13 = s.regs.r13
  status : t.regs.rax = (match Quic.Vget.reference bs with
    | .error code => code.toBitVec
    | .ok _ => (0 : Val))
  memory : t.mem = (match Quic.Vget.reference bs with
    | .error _ => s.mem
    | .ok (k',v,_) => putPair k s.mem (BitVec.ofNat 64 k') (BitVec.ofNat 64 v))

theorem invoke {p c n : Val} {link w : Nat} {bs : List UInt8}
    (e : Enter a s link) (arg : Arguments a.key s p c n)
    (same : wireBytes n s.mem.read p = bs) (wide : Quic.Vget.width n s.mem.read p = w) :
    ∃ t, Decoded a.key s t p c n w link bs := by
  have entry := e.entry arg
  obtain ⟨t,trace,mem,⟨ret,run,stable,regs⟩,_⟩ :=
    Quic.Vget.X86_64.equal.referenceStatus _ _ entry
  have path := Route.invoke entry trace ret
  have pc : t.rip = atOffset a.key.base link := by rw [ret,e.stack,e.ret]
  have eq : available s = n := by rw [available,availablePtr,arg.length,arg.capacity]
  have selected : selectedWidth s = w := by rw [selectedWidth,eq,input,arg.input,wide]
  have eventsEq : expectedTrace (a.key.base-57968) s = leafTrace a.key p c n w := by
    rw [expectedTrace,selected,eq,input,arg.input,availablePtr,arg.length,output,e.out,e.stack,← a.leaf]
    rfl
  rw [eventsEq,pc] at path
  refine ⟨t,path,pc,run,stable,?_,by rw [regs],by rw [regs],by rw [regs],by rw [regs],?_,?_⟩
  · rw [regs];exact congrArg (· + 8) e.stack
  · rw [regs]
    change Quic.Vget.statusWord _ _ _ = _
    rw [eq,input,arg.input,Quic.Vget.statusWord,same]
    cases Quic.Vget.reference bs <;> rfl
  · have off : relativeAddress (fp a.key+56) 8 = fp a.key+64 := by simp [relativeAddress,BitVec.add_assoc]
    rw [mem,referenceMemory,eq,input,arg.input,output,e.out,off,Quic.Vget.writeReference,same]
    cases Quic.Vget.reference bs <;> rfl

end Quic.V2.X86_64
