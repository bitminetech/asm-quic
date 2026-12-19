import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86ByteStep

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

variable {h : Prefix} {d : Controls} {id src dst n i : Nat} {m : Bytes}

def idTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 579, 3, []⟩,
   ⟨p.entry + 582, 3, []⟩,
   ⟨p.entry + 585, 2, []⟩]

theorem idTest (e : Loaded load a) (small : n ≤ 20) (lt : i < n)
    (q : Moving a h d id m src dst n i s) (p141 : At a s 579) :
    ∃ t, Runs a (idTestLog a.b) s t ∧ Moving a h d id m src dst n (i+1) t ∧
      At a t (if i+1 < n then 569 else 587) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (i+1)).toNat = i+1 := nat64 (by omega)
  have right : (BitVec.ofNat 64 n).toNat = n := nat64 (by omega)
  let u142 := op49ffc2 s
  have r141 := site141 e p141
  have p142 : At a u142 582 := by
    refine ⟨?_,p141.live,p141.frame⟩
    change s.rip + 3 = _
    rw [p141.pc,BitVec.add_assoc]
    rfl
  have pos : u142.regs.r10 = BitVec.ofNat 64 (i+1) := by
    change s.regs.r10 + 1 = _
    rw [q.cursor,BitVec.ofNat_add]; rfl
  have count : u142.regs.rcx = BitVec.ofNat 64 n := q.len
  let u143 := op4939ca u142
  have r142 := site142 e p142
  have p143 : At a u143 585 := by
    refine ⟨?_,p142.live,p142.frame⟩
    change u142.rip + 3 = _
    rw [p142.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.b.eval u143.flags = decide (i+1 < n) := by
    change (Flags.sub .q u142.regs.r10 u142.regs.rcx u142.flags).cf = _
    rw [carry,pos,count,left,right]
  have r143 := site143 e p143
  have run := r141.append (r142.append (r143))
  let t := {u143 with rip := (buffers a).entry + BitVec.ofNat 64 (if i+1 < n then 569 else 587)}
  have eq : op72ee u143 = t := by
    unfold op72ee t
    rw [bit,p143.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 585 + 2+(-18) =
        a.b.entry + BitVec.ofNat 64 569 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 569) (by decide),if_true]
    by_cases b : i+1 < n <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.output,q.next,q.prior,q.queued,q.src,q.dst,q.len,pos⟩,rfl,c.live,c.frame⟩
  simpa only [observe,idTestLog,List.cons_append,List.nil_append,p141.pc,p142.pc,p143.pc] using run

def tokenTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 618, 3, []⟩,
   ⟨p.entry + 621, 3, []⟩,
   ⟨p.entry + 624, 2, []⟩]

theorem tokenTest (e : Loaded load a) (small : n ≤ 20) (lt : i < n)
    (q : Moving a h d id m src dst n i s) (p150 : At a s 618) :
    ∃ t, Runs a (tokenTestLog a.b) s t ∧ Moving a h d id m src dst n (i+1) t ∧
      At a t (if i+1 < n then 608 else 626) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (i+1)).toNat = i+1 := nat64 (by omega)
  have right : (BitVec.ofNat 64 n).toNat = n := nat64 (by omega)
  let u151 := op49ffc2 s
  have r150 := site150 e p150
  have p151 : At a u151 621 := by
    refine ⟨?_,p150.live,p150.frame⟩
    change s.rip + 3 = _
    rw [p150.pc,BitVec.add_assoc]
    rfl
  have pos : u151.regs.r10 = BitVec.ofNat 64 (i+1) := by
    change s.regs.r10 + 1 = _
    rw [q.cursor,BitVec.ofNat_add]; rfl
  have count : u151.regs.rcx = BitVec.ofNat 64 n := q.len
  let u152 := op4939ca u151
  have r151 := site151 e p151
  have p152 : At a u152 624 := by
    refine ⟨?_,p151.live,p151.frame⟩
    change u151.rip + 3 = _
    rw [p151.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.b.eval u152.flags = decide (i+1 < n) := by
    change (Flags.sub .q u151.regs.r10 u151.regs.rcx u151.flags).cf = _
    rw [carry,pos,count,left,right]
  have r152 := site152 e p152
  have run := r150.append (r151.append (r152))
  let t := {u152 with rip := (buffers a).entry + BitVec.ofNat 64 (if i+1 < n then 608 else 626)}
  have eq : op72ee u152 = t := by
    unfold op72ee t
    rw [bit,p152.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 624 + 2+(-18) =
        a.b.entry + BitVec.ofNat 64 608 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 608) (by decide),if_true]
    by_cases b : i+1 < n <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.output,q.next,q.prior,q.queued,q.src,q.dst,q.len,pos⟩,rfl,c.live,c.frame⟩
  simpa only [observe,tokenTestLog,List.cons_append,List.nil_append,p150.pc,p151.pc,p152.pc] using run

end Quic.FrameNewCid.X86_64
