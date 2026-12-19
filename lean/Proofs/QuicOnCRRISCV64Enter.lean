import Proofs.QuicOnCRCells
import Proofs.QuicOnCRRISCV64Apply
noncomputable section
namespace Quic.OnCR.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnCR.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def front (b : Buffers) : List Event :=
  [⟨b.entry+0,4,[(.read,b.request+8,8)]⟩,⟨b.entry+2,2,[(.read,b.request,8)]⟩]

theorem enter (e : Loaded load a) :
    ∃ t, Runs a (front a.b) a.initial t ∧ Here a load .start t := by
  have p0 : At (a := a) load a.initial 0 := ⟨by simpa [address,← e.located.entry] using e.pc,.start a⟩
  have src : HasWord a.initial 10 a.b.packet := e.packet
  have req : HasWord a.initial 11 a.b.request := e.request
  have dst : HasWord a.initial 12 a.b.output := e.output
  have align : (a.b.request+8).toNat % 8 = 0 := by
    rw [e.geometry.upperNat]
    have := e.geometry.requestAlign
    omega
  obtain ⟨r0,p1⟩ := one_load8 e p0 (by decide) (src := 11) (dst := 13)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ req 8 rfl (a.b.request+8)
    rfl ⟨by simp,align,.inl e.geometry.upper⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u1 := regStep load.actualEntry 0 a.initial 13 (mappedBytes (mapping a a.initial) (a.b.request+8) 8)
  change At (a := a) load u1 2 at p1
  have req1 : HasWord u1 11 a.b.request := req.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_load8 e p1 (by decide) (src := 11) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ req1 0 rfl a.b.request
    (BitVec.add_zero _) ⟨by simp,e.geometry.requestAlign,.inl e.geometry.lo⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u2 := regStep load.actualEntry 2 u1 11 (mappedBytes (mapping a u1) a.b.request 8)
  change At (a := a) load u2 4 at p2
  have addr : reg u1 .x11 = a.b.request := by
    change u1.regs.get? .x11 = some a.b.request at req1
    simp [reg,req1]
  have last : HasWord u1 13 (mappedBytes (mapping a a.initial) (a.b.request+8) 8) :=
    word_set (validReg _ (by decide)) _
  have first : HasWord u2 11 (mappedBytes (mapping a u1) a.b.request 8) :=
    word_set (validReg _ (by decide)) _
  have words : bytes a u1 = original a := bytes_mem_congr (s := u1) (t := a.initial) rfl
  have orig : Resources a.b (original a) := a.input
  rw [mappedWord (v := a.b.request) (subvalid e.geometry.input e.geometry.lo) words,orig.firstValue] at first
  rw [mappedWord (v := a.b.request+8) (subvalid e.geometry.input e.geometry.upper) (m := original a) rfl,
    orig.stopValue e.geometry] at last
  refine ⟨u2,?_,p2,⟨(src.regKeep (by decide)).regKeep (by decide),
    (dst.regKeep (by decide)).regKeep (by decide),rfl⟩,last.regKeep (by decide),first⟩
  have addr0 : reg a.initial .x11 = a.b.request := by simp [reg,e.request]
  simpa only [observe,e.entry,e.width,addr,addr0,front,List.cons_append,List.nil_append] using r0.append r1

end Quic.OnCR.RISCV64
