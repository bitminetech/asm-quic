import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Return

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

def acceptedLog (p : Buffers) : List Event :=
  [⟨p.entry + 640, 7, []⟩,
   ⟨p.entry + 647, 2, []⟩]

theorem accepted (e : Loaded load a) {m : Bytes} {next : Nat}
    (q : Outcome a m next s) (p155 : At a s 640) :
    ∃ t, Runs a (acceptedLog a.b) s t ∧ Reply a m next 0 t ∧ At a t 665 := by
  have c := q.base
  let u156 := op48c7c000000000 s
  have r155 := site155 e p155
  have p156 : At a u156 647 := by
    refine ⟨?_,p155.live,p155.frame⟩
    change s.rip + 7 = _
    rw [p155.pc,BitVec.add_assoc]
    rfl
  have valid : canonical (u156.rip+2+16) = true := by
    rw [p156.pc,BitVec.add_assoc,BitVec.add_assoc]
    exact canonicalAt e (i := 665) (by decide)
  let u160 := opeb10 u156
  have r156 := site156 e p156 valid
  have p160 : At a u160 665 := by
    refine ⟨?_,c.live,c.frame⟩
    change u156.rip+2+16 = _
    rw [p156.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have run := r155.append (r156)
  have base : Epilogue a m u160 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩
  refine ⟨u160,?_,⟨⟨base,q.output,q.next⟩,rfl⟩,p160⟩
  simpa only [observe,acceptedLog,List.cons_append,List.nil_append,p155.pc,p156.pc] using run

def protocolErrorLog (p : Buffers) : List Event :=
  [⟨p.entry + 649, 7, []⟩,
   ⟨p.entry + 656, 2, []⟩]

theorem protocolError (e : Loaded load a) {m : Bytes} {next : Nat}
    (q : Outcome a m next s) (p157 : At a s 649) :
    ∃ t, Runs a (protocolErrorLog a.b) s t ∧ Reply a m next 10 t ∧ At a t 665 := by
  have c := q.base
  let u158 := op48c7c00a000000 s
  have r157 := site157 e p157
  have p158 : At a u158 656 := by
    refine ⟨?_,p157.live,p157.frame⟩
    change s.rip + 7 = _
    rw [p157.pc,BitVec.add_assoc]
    rfl
  have valid : canonical (u158.rip+2+7) = true := by
    rw [p158.pc,BitVec.add_assoc,BitVec.add_assoc]
    exact canonicalAt e (i := 665) (by decide)
  let u160 := opeb07 u158
  have r158 := site158 e p158 valid
  have p160 : At a u160 665 := by
    refine ⟨?_,c.live,c.frame⟩
    change u158.rip+2+7 = _
    rw [p158.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have run := r157.append (r158)
  have base : Epilogue a m u160 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩
  refine ⟨u160,?_,⟨⟨base,q.output,q.next⟩,rfl⟩,p160⟩
  simpa only [observe,protocolErrorLog,List.cons_append,List.nil_append,p157.pc,p158.pc] using run

def limitErrorLog (p : Buffers) : List Event :=
  [⟨p.entry + 658, 7, []⟩]

theorem limitError (e : Loaded load a) {m : Bytes} {next : Nat}
    (q : Outcome a m next s) (p159 : At a s 658) :
    ∃ t, Runs a (limitErrorLog a.b) s t ∧ Reply a m next 9 t ∧ At a t 665 := by
  have c := q.base
  let u160 := op48c7c009000000 s
  have r159 := site159 e p159
  have p160 : At a u160 665 := by
    refine ⟨?_,p159.live,p159.frame⟩
    change s.rip + 7 = _
    rw [p159.pc,BitVec.add_assoc]
    rfl
  have run := r159
  have base : Epilogue a m u160 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩
  refine ⟨u160,?_,⟨⟨base,q.output,q.next⟩,rfl⟩,p160⟩
  simpa only [observe,limitErrorLog,List.cons_append,List.nil_append,p159.pc] using run

def successLog (p : Buffers) : List Event :=
  [⟨p.entry + 674, 7, []⟩,
   ⟨p.entry + 681, 2, []⟩] ++ exitLog p

theorem success (e : Loaded load a) {m : Bytes}
    (q : Epilogue a m s) (p162 : At a s 674) :
    ∃ t, Runs a (successLog a.b) s t ∧ Done 0 a m t := by
  have c := q
  let u163 := op48c7c000000000 s
  have r162 := site162 e p162
  have p163 : At a u163 681 := by
    refine ⟨?_,p162.live,p162.frame⟩
    change s.rip + 7 = _
    rw [p162.pc,BitVec.add_assoc]
    rfl
  have valid : canonical (u163.rip+2+7) = true := by
    rw [p163.pc,BitVec.add_assoc,BitVec.add_assoc]
    exact canonicalAt e (i := 690) (by decide)
  let u165 := opeb07 u163
  have r163 := site163 e p163 valid
  have p165 : At a u165 690 := by
    refine ⟨?_,c.live,c.frame⟩
    change u163.rip+2+7 = _
    rw [p163.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have run := r162.append (r163)
  have base : Epilogue a m u165 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩
  obtain ⟨t,after,out,_⟩ := restore_exit (code := 0) e base p165.pc rfl
  refine ⟨t,?_,out⟩
  simpa only [observe,successLog,List.cons_append,List.nil_append,p162.pc,p163.pc] using run.append after

def invalidLog (p : Buffers) : List Event :=
  [⟨p.entry + 683, 7, []⟩] ++ exitLog p

theorem invalid (e : Loaded load a) {m : Bytes}
    (q : Epilogue a m s) (p164 : At a s 683) :
    ∃ t, Runs a (invalidLog a.b) s t ∧ Done 2 a m t := by
  have c := q
  let u165 := op48c7c002000000 s
  have r164 := site164 e p164
  have p165 : At a u165 690 := by
    refine ⟨?_,p164.live,p164.frame⟩
    change s.rip + 7 = _
    rw [p164.pc,BitVec.add_assoc]
    rfl
  have run := r164
  have base : Epilogue a m u165 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩
  obtain ⟨t,after,out,_⟩ := restore_exit (code := 2) e base p165.pc rfl
  refine ⟨t,?_,out⟩
  simpa only [observe,invalidLog,List.cons_append,List.nil_append,p164.pc] using run.append after

end Quic.FrameNewCid.X86_64
