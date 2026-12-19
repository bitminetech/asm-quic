import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86CopyRun

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.X86_64 (carry)

variable {h : Prefix} {d : Controls} {id off : Nat} {m : Bytes}

def idStartLog (p : Buffers) : List Event :=
  [⟨p.entry + 558, 4, []⟩,
   ⟨p.entry + 562, 7, []⟩]

theorem idStart (e : Loaded load a)
    (q : Destination a h d id m off s) (p137 : At a s 558) :
    ∃ t, Runs a (idStartLog a.b) s t ∧
      Moving a h d id m (h.cursor+1) (off+8) h.size 0 t ∧ At a t 569 := by
  have z := q.plan
  have c := z.base
  let u138 := op488d7f08 s
  have r137 := site137 e p137
  have p138 : At a u138 562 := by
    refine ⟨?_,p137.live,p137.frame⟩
    change s.rip + 4 = _
    rw [p137.pc,BitVec.add_assoc]
    rfl
  let u139 := op49c7c200000000 u138
  have r138 := site138 e p138
  have p139 : At a u139 569 := by
    refine ⟨?_,p138.live,p138.frame⟩
    change u138.rip + 7 = _
    rw [p138.pc,BitVec.add_assoc]
    rfl
  have run := r137.append (r138)
  refine ⟨u139,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,z.conn,z.output,z.next,z.prior,z.queued,z.src,?_,z.len,rfl⟩,p139⟩
  · simpa only [observe,idStartLog,List.cons_append,List.nil_append,p137.pc,p138.pc] using run
  · change s.regs.rdi + 8 = _
    simp only [q.dst,slotByte,BitVec.ofNat_add,BitVec.add_assoc]
    all_goals rfl

def tokenStartLog (p : Buffers) : List Event :=
  [⟨p.entry + 587, 3, []⟩,
   ⟨p.entry + 590, 4, []⟩,
   ⟨p.entry + 594, 7, []⟩,
   ⟨p.entry + 601, 7, []⟩]

theorem tokenStart (e : Loaded load a)
    (q : Moving a h d id m (h.cursor+1) (off+8) h.size h.size s) (p144 : At a s 587) :
    ∃ t, Runs a (tokenStartLog a.b) s t ∧
      Moving a h d id m (h.cursor+1+h.size) (off+40) 16 0 t ∧ At a t 608 := by
  have z := q
  have c := z.base
  let u145 := op4801cd s
  have r144 := site144 e p144
  have p145 : At a u145 590 := by
    refine ⟨?_,p144.live,p144.frame⟩
    change s.rip + 3 = _
    rw [p144.pc,BitVec.add_assoc]
    rfl
  let u146 := op488d7f20 u145
  have r145 := site145 e p145
  have p146 : At a u146 594 := by
    refine ⟨?_,p145.live,p145.frame⟩
    change u145.rip + 4 = _
    rw [p145.pc,BitVec.add_assoc]
    rfl
  let u147 := op49c7c200000000 u146
  have r146 := site146 e p146
  have p147 : At a u147 601 := by
    refine ⟨?_,p146.live,p146.frame⟩
    change u146.rip + 7 = _
    rw [p146.pc,BitVec.add_assoc]
    rfl
  let u148 := op48c7c110000000 u147
  have r147 := site147 e p147
  have p148 : At a u148 608 := by
    refine ⟨?_,p147.live,p147.frame⟩
    change u147.rip + 7 = _
    rw [p147.pc,BitVec.add_assoc]
    rfl
  have run := r144.append (r145.append (r146.append (r147)))
  refine ⟨u148,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,z.conn,z.output,z.next,z.prior,z.queued,?_,?_,rfl,rfl⟩,p148⟩
  · simpa only [observe,tokenStartLog,List.cons_append,List.nil_append,p144.pc,p145.pc,p146.pc,p147.pc] using run
  · change s.regs.rbp + s.regs.rcx = _
    simp only [q.src,q.len,relativeAddress,BitVec.ofNat_add,BitVec.add_assoc]
  · change s.regs.rdi + 32 = _
    simp only [q.dst,slotByte,BitVec.ofNat_add,BitVec.add_assoc]
    all_goals rfl

end Quic.FrameNewCid.X86_64
