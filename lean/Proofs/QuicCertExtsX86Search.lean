import Proofs.QuicCertExtsX86Halfword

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



structure SavedKey (a : Invocation os) (s : Cpu) (pc : Nat) (d : Target) : Prop where
  measured : Measured a s pc d.pos d.width d.stop d.count
  packedWord : wordAt (bytes s.mem) (localAt a.b 24) = d.suffix

structure Lookup (a : Invocation os) (s : Cpu) (pc : Nat) (d : Target) : Prop where
  key : SavedKey a s pc d
  firstReg : s.regs.r8 = BitVec.ofNat 64 d.pos
  sizeReg : s.regs.r9 = BitVec.ofNat 64 d.width

structure Searching (a : Invocation os) (s : Cpu) (pc : Nat) (d : Target) (j : Nat) : Prop where
  lookup : Lookup a s pc d
  index : s.regs.rax = rowAt os.profile a.b j

variable {d : Target} {j old len k : Nat} {x y : UInt8}

def startRowsLog (b : Buffers) : List Event :=
  [⟨b.entry + 397,5,[(.write,localAt b 24,8)]⟩,
   ⟨b.entry + 402,8,[]⟩]

theorem startRowsScope (e : Loaded load a) :
    Scoped os.profile a.b (startRowsLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 397) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,localAt a.b 24,8) from .inr (localCell g (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 402) (w := 8) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem startRows (e : Loaded load a)
    (c : Scanned a s d.pos d.width d.stop d.count d.suffix) :
    ∃ t, Runs a (startRowsLog a.b) s t ∧ Work os.profile a.b (bytes s.mem) (bytes t.mem) ∧
      Searching a t 410 d 0 := by
  obtain ⟨prev,scan⟩ := c
  have h := scan.measured.ready.active
  have p := h.atPC
  let u96 := op4889542418 s
  have r95 := site95 e p
  have ptr : s.regs.rsp+24 = localAt a.b 24 := by rw [h.stack];rfl
  obtain ⟨fr,bank,work,packedWord,rest⟩ := putLocal e (d := 24) (v := d.suffix)
    (t := u96) (by decide) p.frame h.bank (by unfold u96 op4889542418;rw [ptr,scan.packedWord])
  have first := (rest 0 (by decide) (by decide)).trans scan.measured.first
  have width := (rest 8 (by decide) (by decide)).trans scan.measured.widthWord
  have p96 : At a u96 402 := by
    refine ⟨?_,p.live,fr⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u97 := op488d842480000000 u96
  have r96 := site96 e p96
  have p97 : At a u97 410 := by
    refine ⟨?_,p96.live,p96.frame⟩
    change u96.rip + 8 = _
    rw [p96.pc,BitVec.add_assoc]
    rfl
  have run := r95.append (r96)
  simp only [observe,p.pc,p96.pc,List.cons_append,List.nil_append] at run
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,ptr] at run
  have live : Live a u97 410 := ⟨p97,h.stack,bank,h.ambient,h.out⟩
  have b := scan.measured.ready
  refine ⟨u97,run,work,⟨⟨⟨⟨live,b.base,b.pos,b.stop,b.table⟩,scan.measured.limit,
    first,width⟩,packedWord⟩,scan.firstReg,scan.sizeReg⟩,?_⟩
  change s.regs.rsp + 128 = _
  rw [h.stack];exact slotAt a.b os 96

end Quic.CertExts.X86_64
