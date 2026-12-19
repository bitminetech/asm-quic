import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Return

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.ARM64 (compareFlags compareCarry)

def acceptedLog (p : Buffers) : List Event :=
  [⟨p.entry + 564, 4, []⟩,
   ⟨p.entry + 568, 4, []⟩]

theorem accepted (e : Loaded load a) {m : Bytes} {next : Nat}
    (q : Outcome a m next s) (p141 : At a s 564) :
    ∃ t, Runs a (acceptedLog a.b) s t ∧ Reply a m next 0 t ∧ At a t 584 := by
  have c := q.base
  let u142 := opd2800007 s
  have r141 := site141 e p141
  have p142 : At a u142 568 := by
    refine ⟨?_,p141.live,p141.frame⟩
    change s.pc + 4 = _
    rw [p141.pc,BitVec.add_assoc]
    rfl
  let u146 := op14000004 u142
  have r142 := site142 e p142
  have p146 : At a u146 584 := by
    refine ⟨?_,c.live,c.frame⟩
    change u142.pc+16 = _
    rw [p142.pc,BitVec.add_assoc]
    rfl
  have run := r141.append (r142)
  have base : Epilogue a m u146 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  refine ⟨u146,?_,⟨⟨base,q.output,q.next⟩,rfl⟩,p146⟩
  simpa only [observe,acceptedLog,List.cons_append,List.nil_append] using run

def protocolErrorLog (p : Buffers) : List Event :=
  [⟨p.entry + 572, 4, []⟩,
   ⟨p.entry + 576, 4, []⟩]

theorem protocolError (e : Loaded load a) {m : Bytes} {next : Nat}
    (q : Outcome a m next s) (p143 : At a s 572) :
    ∃ t, Runs a (protocolErrorLog a.b) s t ∧ Reply a m next 10 t ∧ At a t 584 := by
  have c := q.base
  let u144 := opd2800147 s
  have r143 := site143 e p143
  have p144 : At a u144 576 := by
    refine ⟨?_,p143.live,p143.frame⟩
    change s.pc + 4 = _
    rw [p143.pc,BitVec.add_assoc]
    rfl
  let u146 := op14000002 u144
  have r144 := site144 e p144
  have p146 : At a u146 584 := by
    refine ⟨?_,c.live,c.frame⟩
    change u144.pc+8 = _
    rw [p144.pc,BitVec.add_assoc]
    rfl
  have run := r143.append (r144)
  have base : Epilogue a m u146 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  refine ⟨u146,?_,⟨⟨base,q.output,q.next⟩,rfl⟩,p146⟩
  simpa only [observe,protocolErrorLog,List.cons_append,List.nil_append] using run

def limitErrorLog (p : Buffers) : List Event :=
  [⟨p.entry + 580, 4, []⟩]

theorem limitError (e : Loaded load a) {m : Bytes} {next : Nat}
    (q : Outcome a m next s) (p145 : At a s 580) :
    ∃ t, Runs a (limitErrorLog a.b) s t ∧ Reply a m next 9 t ∧ At a t 584 := by
  have c := q.base
  let u146 := opd2800127 s
  have r145 := site145 e p145
  have p146 : At a u146 584 := by
    refine ⟨?_,p145.live,p145.frame⟩
    change s.pc + 4 = _
    rw [p145.pc,BitVec.add_assoc]
    rfl
  have run := r145
  have base : Epilogue a m u146 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  refine ⟨u146,?_,⟨⟨base,q.output,q.next⟩,rfl⟩,p146⟩
  simpa only [observe,limitErrorLog,List.cons_append,List.nil_append] using run

def successLog (p : Buffers) : List Event :=
  [⟨p.entry + 588, 4, []⟩,
   ⟨p.entry + 592, 4, []⟩] ++ exitLog p

theorem success (e : Loaded load a) {m : Bytes}
    (q : Epilogue a m s) (p147 : At a s 588) :
    ∃ t, Runs a (successLog a.b) s t ∧ Done 0 a m t := by
  have c := q
  let u148 := opd2800000 s
  have r147 := site147 e p147
  have p148 : At a u148 592 := by
    refine ⟨?_,p147.live,p147.frame⟩
    change s.pc + 4 = _
    rw [p147.pc,BitVec.add_assoc]
    rfl
  let u150 := op14000002 u148
  have r148 := site148 e p148
  have p150 : At a u150 600 := by
    refine ⟨?_,c.live,c.frame⟩
    change u148.pc+8 = _
    rw [p148.pc,BitVec.add_assoc]
    rfl
  have run := r147.append (r148)
  have base : Epilogue a m u150 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  obtain ⟨t,after,out,_⟩ := restore_exit (code := 0) e base p150.pc rfl
  refine ⟨t,?_,out⟩
  simpa only [observe,successLog,List.cons_append,List.nil_append] using run.append after

def invalidLog (p : Buffers) : List Event :=
  [⟨p.entry + 596, 4, []⟩] ++ exitLog p

theorem invalid (e : Loaded load a) {m : Bytes}
    (q : Epilogue a m s) (p149 : At a s 596) :
    ∃ t, Runs a (invalidLog a.b) s t ∧ Done 2 a m t := by
  have c := q
  let u150 := opd2800040 s
  have r149 := site149 e p149
  have p150 : At a u150 600 := by
    refine ⟨?_,p149.live,p149.frame⟩
    change s.pc + 4 = _
    rw [p149.pc,BitVec.add_assoc]
    rfl
  have run := r149
  have base : Epilogue a m u150 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  obtain ⟨t,after,out,_⟩ := restore_exit (code := 2) e base p150.pc rfl
  refine ⟨t,?_,out⟩
  simpa only [observe,invalidLog,List.cons_append,List.nil_append] using run.append after

end Quic.FrameNewCid.ARM64
