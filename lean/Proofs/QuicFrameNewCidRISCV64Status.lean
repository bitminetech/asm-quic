import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Return

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

def acceptedLog (p : Buffers) : List Event :=
  [⟨p.entry + 448, 4, []⟩,
   ⟨p.entry + 450, 2, []⟩]

theorem accepted (e : Loaded load a) {m : Bytes} {next : Nat}
    (q : Outcome a m next s) (p143 : At (a := a) load s 448) :
    ∃ t, Runs a (acceptedLog a.b) s t ∧ Reply a m next 0 t ∧ At (a := a) load t 458 := by
  have c := q.base
  obtain ⟨r143,p144⟩ := one_addi e p143 (by decide) (src := 0) (dst := 17)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u144 := regStep load.actualEntry 448 s 17 (0#64)
  change At (a := a) load u144 450 at p144
  have w143 : HasWord u144 17 (0#64) := word_set (validReg _ (by decide)) _
  obtain ⟨r144,p148⟩ := one_jal e p144 (by decide) (dest := 458) 8 rfl (pc_relative _ _ rfl) (by decide)
  let u148 := jumpStep load.actualEntry 450 u144 (address load.actualEntry 458)
  change At (a := a) load u148 458 at p148
  have run := r143.append (r144)
  have base : Epilogue a m u148 := ⟨c.frame.mem p148.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).jump⟩
  refine ⟨u148,?_,⟨⟨base,(q.output.regKeep (by decide)).jump,(q.next.regKeep (by decide)).jump,q.init.write.jump⟩,w143.jump⟩,p148⟩
  simpa only [observe,acceptedLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def protocolErrorLog (p : Buffers) : List Event :=
  [⟨p.entry + 452, 4, []⟩,
   ⟨p.entry + 454, 2, []⟩]

theorem protocolError (e : Loaded load a) {m : Bytes} {next : Nat}
    (q : Outcome a m next s) (p145 : At (a := a) load s 452) :
    ∃ t, Runs a (protocolErrorLog a.b) s t ∧ Reply a m next 10 t ∧ At (a := a) load t 458 := by
  have c := q.base
  obtain ⟨r145,p146⟩ := one_addi e p145 (by decide) (src := 0) (dst := 17)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 10 rfl
  let u146 := regStep load.actualEntry 452 s 17 (10#64)
  change At (a := a) load u146 454 at p146
  have w145 : HasWord u146 17 (10#64) := word_set (validReg _ (by decide)) _
  obtain ⟨r146,p148⟩ := one_jal e p146 (by decide) (dest := 458) 4 rfl (pc_relative _ _ rfl) (by decide)
  let u148 := jumpStep load.actualEntry 454 u146 (address load.actualEntry 458)
  change At (a := a) load u148 458 at p148
  have run := r145.append (r146)
  have base : Epilogue a m u148 := ⟨c.frame.mem p148.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).jump⟩
  refine ⟨u148,?_,⟨⟨base,(q.output.regKeep (by decide)).jump,(q.next.regKeep (by decide)).jump,q.init.write.jump⟩,w145.jump⟩,p148⟩
  simpa only [observe,protocolErrorLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def limitErrorLog (p : Buffers) : List Event :=
  [⟨p.entry + 456, 4, []⟩]

theorem limitError (e : Loaded load a) {m : Bytes} {next : Nat}
    (q : Outcome a m next s) (p147 : At (a := a) load s 456) :
    ∃ t, Runs a (limitErrorLog a.b) s t ∧ Reply a m next 9 t ∧ At (a := a) load t 458 := by
  have c := q.base
  obtain ⟨r147,p148⟩ := one_addi e p147 (by decide) (src := 0) (dst := 17)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 9 rfl
  let u148 := regStep load.actualEntry 456 s 17 (9#64)
  change At (a := a) load u148 458 at p148
  have w147 : HasWord u148 17 (9#64) := word_set (validReg _ (by decide)) _
  have run := r147
  have base : Epilogue a m u148 := ⟨c.frame.mem p148.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide))⟩
  refine ⟨u148,?_,⟨⟨base,(q.output.regKeep (by decide)),(q.next.regKeep (by decide)),q.init.write⟩,w147⟩,p148⟩
  simpa only [observe,limitErrorLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def successLog (p : Buffers) : List Event :=
  [⟨p.entry + 466, 2, []⟩,
   ⟨p.entry + 468, 4, []⟩] ++ exitLog p

theorem success (e : Loaded load a) {m : Bytes}
    (q : Epilogue a m s) (p150 : At (a := a) load s 466) :
    ∃ t, Runs a (successLog a.b) s t ∧ Done 0 a m t := by
  have c := q
  obtain ⟨r150,p151⟩ := one_addi e p150 (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u151 := regStep load.actualEntry 466 s 10 (0#64)
  change At (a := a) load u151 468 at p151
  have w150 : HasWord u151 10 (0#64) := word_set (validReg _ (by decide)) _
  obtain ⟨r151,p153⟩ := one_jal e p151 (by decide) (dest := 472) 4 rfl (pc_relative _ _ rfl) (by decide)
  let u153 := jumpStep load.actualEntry 468 u151 (address load.actualEntry 472)
  change At (a := a) load u153 472 at p153
  have run := r150.append (r151)
  have base : Epilogue a m u153 := ⟨c.frame.mem p153.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).jump⟩
  obtain ⟨t,after,out,_⟩ := restore_exit (code := 0) e base (by rw [e.entry]; exact p153.pc) w150.jump
  refine ⟨t,?_,out⟩
  simpa only [observe,successLog,List.cons_append,List.nil_append,e.entry,e.width] using run.append after

def invalidLog (p : Buffers) : List Event :=
  [⟨p.entry + 470, 2, []⟩] ++ exitLog p

theorem invalid (e : Loaded load a) {m : Bytes}
    (q : Epilogue a m s) (p152 : At (a := a) load s 470) :
    ∃ t, Runs a (invalidLog a.b) s t ∧ Done 2 a m t := by
  have c := q
  obtain ⟨r152,p153⟩ := one_addi e p152 (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  let u153 := regStep load.actualEntry 470 s 10 (2#64)
  change At (a := a) load u153 472 at p153
  have w152 : HasWord u153 10 (2#64) := word_set (validReg _ (by decide)) _
  have run := r152
  have base : Epilogue a m u153 := ⟨c.frame.mem p153.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide))⟩
  obtain ⟨t,after,out,_⟩ := restore_exit (code := 2) e base (by rw [e.entry]; exact p153.pc) w152
  refine ⟨t,?_,out⟩
  simpa only [observe,invalidLog,List.cons_append,List.nil_append,e.entry,e.width] using run.append after

end Quic.FrameNewCid.RISCV64
