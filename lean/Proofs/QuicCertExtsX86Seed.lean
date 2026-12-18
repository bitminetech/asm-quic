import Proofs.QuicCertExtsX86Width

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



structure Folding (a : Invocation os) (s : Cpu) (off pos width stop n cursor : Nat)
    (prev : UInt8) (acc : Address) : Prop where
  measured : Measured a s off pos width stop n
  index : s.regs.rax = BitVec.ofNat 64 cursor
  prior : s.regs.rcx = prev.toBitVec.setWidth 64
  packedWord : s.regs.rdx = acc
  firstReg : s.regs.r8 = BitVec.ofNat 64 pos
  sizeReg : s.regs.r9 = BitVec.ofNat 64 width

def seedLog (b : Buffers) : List Event :=
  [⟨b.entry + 329,5,[(.write,localAt b 8,8)]⟩,
   ⟨b.entry + 334,3,[]⟩,
   ⟨b.entry + 337,2,[]⟩,
   ⟨b.entry + 339,2,[]⟩]

theorem seedScope (e : Loaded load a) :
    Scoped os.profile a.b (seedLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 329) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,localAt a.b 8,8) from .inr (localCell g (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 334) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 337) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 339) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem seed (e : Loaded load a) {i n pos width stop : Nat}
    (c : Width a s 329 i pos width stop n) :
    ∃ t, Runs a (seedLog a.b) s t ∧ Work os.profile a.b (bytes s.mem) (bytes t.mem) ∧
      Folding a t 341 pos width stop n pos 0 0 := by
  have b := c.ready
  have h := b.active
  have p := h.atPC
  let u79 := op4c894c2408 s
  have r78 := site78 e p
  have ptr : s.regs.rsp+8 = localAt a.b 8 := by rw [h.stack];rfl
  obtain ⟨fr,bank,work,size,rest⟩ := putLocal e (d := 8) (v := BitVec.ofNat 64 width)
    (t := u79) (by decide) p.frame h.bank (by unfold u79 op4c894c2408;rw [ptr,c.widthWord])
  have first := (rest 0 (by decide) (by decide)).trans c.first
  have p79 : At a u79 334 := by
    refine ⟨?_,p.live,fr⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u80 := op4c89c0 u79
  have r79 := site79 e p79
  have p80 : At a u80 337 := by
    refine ⟨?_,p79.live,p79.frame⟩
    change u79.rip + 3 = _
    rw [p79.pc,BitVec.add_assoc]
    rfl
  let u81 := op31c9 u80
  have r80 := site80 e p80
  have p81 : At a u81 339 := by
    refine ⟨?_,p80.live,p80.frame⟩
    change u80.rip + 2 = _
    rw [p80.pc,BitVec.add_assoc]
    rfl
  let u82 := op31d2 u81
  have r81 := site81 e p81
  have p82 : At a u82 341 := by
    refine ⟨?_,p81.live,p81.frame⟩
    change u81.rip + 2 = _
    rw [p81.pc,BitVec.add_assoc]
    rfl
  have run := r78.append (r79.append (r80.append (r81)))
  simp only [observe,p.pc,p79.pc,p80.pc,p81.pc,List.cons_append,List.nil_append] at run
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,ptr] at run
  have live : Live a u82 341 := ⟨p82,h.stack,bank,h.ambient,h.out⟩
  exact ⟨u82,run,work,⟨⟨live,b.base,b.pos,b.stop,b.table⟩,c.limit,first,size⟩,c.cursor,rfl,rfl,c.cursor,c.widthWord⟩

end Quic.CertExts.X86_64
