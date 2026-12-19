import Proofs.QuicCryptoOutRISCV64Pack
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def launchLog (p : Buffers) : List Event :=
  [⟨p.entry + 82, 2, []⟩,
   ⟨p.entry + 84, 4, []⟩,
   ⟨p.entry + 86, 2, []⟩,
   ⟨p.entry + 88, 4, []⟩]

theorem launchScope (e : Loaded load a) :
    Scoped .linuxRV a.b (launchLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  refine Scoped.cons (g.observed (d := 82) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 86) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem launch (e : Loaded load a) (d : Packed a s) :
    ∃ t, Runs a (launchLog a.b) s t ∧ InCall a t := by
  have c := d.held
  have h := d.base
  have p31 := h.here
  rw [e.caller] at p31
  have rhs31 : HasWord s 9 (a.b.state) := c.state
  obtain ⟨r31,p32⟩ := one_add e p31 (by decide) (lhs := 0) (rhs := 9) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs31 rfl
  rw [show (0 : Address) + (a.b.state) = a.b.state from BitVec.zero_add _] at r31 p32
  let u32 := regStep load.actualEntry 82 s 10 (a.b.state)
  change At (a := a) load u32 84 at p32
  have lhs32 : HasWord u32 2 (frameBase a.b) := (h.sp).regKeep (by decide)
  obtain ⟨r32,p33⟩ := one_addi e p32 (by decide) (src := 2) (dst := 11) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs32 112 rfl
  let u33 := regStep load.actualEntry 84 u32 11 (frameBase a.b + 112)
  change At (a := a) load u33 86 at p33
  have lhs33 : HasWord u33 2 (frameBase a.b) := ((h.sp).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r33,p34⟩ := one_addi e p33 (by decide) (src := 2) (dst := 12) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs33 120 rfl
  let u34 := regStep load.actualEntry 86 u33 12 (frameBase a.b + 120)
  change At (a := a) load u34 88 at p34
  let t := callStep load.actualEntry 88 a.b.alloc u34
  obtain ⟨r34,dest,frame,link⟩ := one_call e p34 (by decide) rfl
    (-18664) rfl _ (alloc_target e) (alloc_aligned e)
  have run := r31.append (r32.append (r33.append r34))
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  refine ⟨t,?_,⟨h.framed.mem frame rfl,?_,dest,link,?_,?_,?_⟩,d.stage,
    c.bank,?_,?_,?_,?_,?_⟩
  · unfold launchLog;rw [e.entry];exact run
  · exact ((((h.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact (((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · rw [requestAddr]
    exact ((word_set (n := 11) (validReg _ (by decide)) _).regKeep (by decide)).callKeep (by decide)
  · rw [outputAddr]
    exact (word_set (n := 12) (validReg _ (by decide)) _).callKeep (by decide)
  · exact ((((c.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((c.msg).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((c.slot).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((c.tls).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((c.count).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)

end Quic.CryptoOut.RISCV64
