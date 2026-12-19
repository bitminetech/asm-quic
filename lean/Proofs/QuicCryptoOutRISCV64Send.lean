import Proofs.QuicCryptoOutRISCV64Form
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

def sendLog (p : Buffers) : List Event :=
  [⟨p.entry + 132, 4, []⟩,
   ⟨p.entry + 134, 2, []⟩,
   ⟨p.entry + 136, 4, []⟩,
   ⟨p.entry + 138, 4, []⟩]

theorem sendScope (e : Loaded load a) :
    Scoped .linuxRV a.b (sendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  refine Scoped.cons (g.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 134) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 136) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 138) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure Transfer (a : Invocation) (s : RAMMachine) : Prop where
  frame : Framed a s
  held : Held a s
  args : Descriptor .linuxRV a.b a.x (bytes a s)
  pc : s.regs.get? .PC = some a.b.append
  link : s.regs.get? .x1 = some (a.b.entry + 142)
  sp : HasWord s 2 (frameBase a.b)
  state : HasWord s 10 (a.b.state + BitVec.ofNat 64 a.x.request.transcript)
  msg : HasWord s 11 (a.b.msg)
  desc : HasWord s 12 (a.b.descriptor .linuxRV)

theorem send (e : Loaded load a) (d : Formed a s) :
    ∃ t, Runs a (sendLog a.b) s t ∧ Transfer a t := by
  have c := d.held
  have h := d.base
  have p48 := h.here
  rw [e.caller] at p48
  have rhs48 : HasWord s 18 (a.b.state + BitVec.ofNat 64 a.x.request.transcript) := c.tls
  obtain ⟨r48,p49⟩ := one_add e p48 (by decide) (lhs := 0) (rhs := 18) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs48 rfl
  rw [show (0 : Address) + (a.b.state + BitVec.ofNat 64 a.x.request.transcript) = a.b.state + BitVec.ofNat 64 a.x.request.transcript from BitVec.zero_add _] at r48 p49
  let u49 := regStep load.actualEntry 132 s 10 (a.b.state + BitVec.ofNat 64 a.x.request.transcript)
  change At (a := a) load u49 134 at p49
  have rhs49 : HasWord u49 20 (a.b.msg) := (c.msg).regKeep (by decide)
  obtain ⟨r49,p50⟩ := one_add e p49 (by decide) (lhs := 0) (rhs := 20) (dst := 11)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs49 rfl
  rw [show (0 : Address) + (a.b.msg) = a.b.msg from BitVec.zero_add _] at r49 p50
  let u50 := regStep load.actualEntry 134 u49 11 (a.b.msg)
  change At (a := a) load u50 136 at p50
  have lhs50 : HasWord u50 2 (frameBase a.b) := ((h.sp).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r50,p51⟩ := one_addi e p50 (by decide) (src := 2) (dst := 12) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs50 112 rfl
  let u51 := regStep load.actualEntry 136 u50 12 (frameBase a.b + 112)
  change At (a := a) load u51 138 at p51
  let t := callStep load.actualEntry 138 a.b.append u51
  have aligned : a.b.append.toNat % 4 = 0 :=
    e.aligned (a.b.appendCode .linuxRV) (by simp [Buffers.images])
  obtain ⟨r51,dest,frame,link⟩ := one_call e p51 (by decide) rfl
    (-1962) rfl _ (append_target e) aligned
  have run := r48.append (r49.append (r50.append r51))
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  refine ⟨t,?_,h.framed.mem frame rfl,⟨c.bank,?_,?_,?_,?_,?_⟩,d.args,dest,link,?_,?_,?_,?_⟩
  · unfold sendLog;rw [e.entry];exact run
  · exact ((((c.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((c.msg).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((c.slot).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((c.tls).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((c.count).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((h.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact (((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((word_set (n := 11) (validReg _ (by decide)) _).regKeep (by decide)).callKeep (by decide)
  · rw [descriptorAddr]
    exact (word_set (n := 12) (validReg _ (by decide)) _).callKeep (by decide)

end Quic.CryptoOut.RISCV64
