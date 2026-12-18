import Proofs.QuicOnStreamFrameRISCV64InsertBack
import Proofs.QuicOnStreamFrameRISCV64Return

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Exiting (a : Invocation) (s : RAMMachine) : Prop where
  base : Epilogue a (bytes a s) s
  pc : s.regs.get? .PC = some (address (buffers a).entry 180)

def jumpLog (p : Buffers) : List Event :=
  [⟨p.entry + 168, 4, []⟩]

def resetLog (p : Buffers) : List Event :=
  [⟨p.entry + 180, 4, []⟩]

def finishLog (p : Buffers) := resetLog p ++ exitLog p

theorem finish (e : Loaded load a) (k : Exiting a s) :
    ∃ t, Runs a (finishLog a.b) s t ∧ Done 0 a (bytes a s) t ∧
      bytes a t = bytes a s := by
  have c := k.base
  have p := c.atPC e k.pc

  obtain ⟨step,atU⟩ := one_addi e p (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u := regStep load.actualEntry 180 s 10 0
  change At (a := a) load u 182 at atU
  have result : HasWord u 10 0 := word_set (validReg _ (by decide)) _
  have ep : Epilogue a (bytes a s) u := ⟨c.frame.mem atU.frame rfl,c.view,c.spill,c.sp.regKeep (by decide)⟩
  have pc : u.regs.get? .PC = some (address (buffers a).entry 182) := by rw [e.entry]; exact atU.pc
  obtain ⟨t,path,d,eq⟩ := restore_exit e ep pc result
  refine ⟨t,?_,d,eq⟩
  have head : Runs a (resetLog a.b) s u := by
    simp only [observe,e.width] at step
    unfold resetLog
    rw [e.located.entry]
    exact step
  exact head.append path

theorem afterInsert (e : Loaded load a) (c : Epilogue a (bytes a s) s)
    (pc : s.regs.get? .PC = some (a.b.segmentResume .linuxRV)) :
    ∃ t, Runs a (jumpLog a.b) s t ∧ Exiting a t ∧ bytes a t = bytes a s := by
  have link : s.regs.get? .PC = some (address (buffers a).entry 168) := by rw [pc]; rfl
  have p := c.atPC e link

  obtain ⟨step,atT⟩ := one_jal e p (by decide) (dest := 180) 12 rfl (pc_relative _ _ rfl) (by decide)
  refine ⟨_,?_,⟨⟨c.frame.mem atT.frame rfl,c.view,c.spill,jump_keeps c.sp (by decide) (by decide)⟩,?_⟩,rfl⟩
  · simp only [observe,e.width] at step
    unfold jumpLog
    rw [e.located.entry]; exact step
  · rw [e.entry]; exact atT.pc

end Quic.OnStreamFrame.RISCV64
