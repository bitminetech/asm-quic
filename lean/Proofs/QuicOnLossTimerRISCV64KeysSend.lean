import Proofs.QuicOnLossTimerRISCV64Call
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

def keysSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 234, 2, []⟩,
   ⟨p.entry + 236, 4, [(.write, frameBase p + 128,8)]⟩,
   ⟨p.entry + 238, 2, []⟩,
   ⟨p.entry + 240, 4, []⟩,
   ⟨p.entry + 242, 4, []⟩]

theorem keysSendScope (e : Loaded load a) :
    Scoped .linuxRV a.b (keysSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 234) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 236) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 128,8) from .inr (frameStore e 128 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 238) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 240) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 242) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem keysSend (e : Loaded load a) (z : SpaceEnv a)
    (c : Ready a s 234) (value : 1 = x)
    (valid : Space.Registered.validIndex x) :
    ∃ t, Runs a (keysSendLog a.b) s t ∧ Depart a .keys x s t := by
  have lo := e.geometry.pnInput
  have bank : Saved a (bytes a s) := c.bank
  have p90 := c.here
  rw [e.caller] at p90
  obtain ⟨r90,p91⟩ := one_addi e p90 (by decide) (src := 0) (dst := 11)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (1) rfl
  let u91 := regStep load.actualEntry 234 s 11 (1)
  change At (a := a) load u91 236 at p91
  have input : HasWord u91 11 x := by rw [← value];exact word_set (validReg _ (by decide)) _
  have sp : HasWord u91 2 (frameBase a.b) := c.sp.regKeep (by decide)
  have wr : canWrite a.b (a.b.pnInput .linuxRV) 8 := ⟨by decide,lo.aligned,.inr lo.write⟩
  obtain ⟨r91,p92⟩ := one_store8 e p91 (by decide) (base := 2) (src := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ x _ sp input 128 rfl (pnInputAddr a.b).symm wr lo.aligned
  let u92 := storeStep load.actualEntry 236 u91 (a.physical (a.b.pnInput .linuxRV)) 8 (x.setWidth 64)
  change At (a := a) load u92 238 at p92
  obtain ⟨fr,bytes0⟩ := store_at e (s := u91) (c.framed.mem p91.frame rfl)
    p92.frame wr (w := x) (off := 236) rfl
  change bytes a u92 = written (bytes a s) _ _ at bytes0
  have bank0 := bank.store e (localInput e) x
  have view0 := c.view.stack e.geometry lo.read x
  rw [←bytes0] at bank0 view0
  have lhs92 : HasWord u92 2 (frameBase a.b) := sp.storeKeep
  obtain ⟨r92,p93⟩ := one_addi e p92 (by decide) (src := 2) (dst := 10) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs92 128 rfl
  let u93 := regStep load.actualEntry 238 u92 10 (frameBase a.b + 128)
  change At (a := a) load u93 240 at p93
  have lhs93 : HasWord u93 2 (frameBase a.b) := (sp.storeKeep).regKeep (by decide)
  obtain ⟨r93,p94⟩ := one_addi e p93 (by decide) (src := 2) (dst := 11) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs93 136 rfl
  let u94 := regStep load.actualEntry 240 u93 11 (frameBase a.b + 136)
  change At (a := a) load u94 242 at p94
  let t := callStep load.actualEntry 242 (a.b.child .space) u94
  obtain ⟨r94,dest,frame,link⟩ := one_call e p94 (by decide) rfl
    (-5602) rfl _ (target6 e) z.aligned
  have run := r90.append (r91.append (r92.append (r93.append (r94))))
  simp only [observe,e.width,reg2 sp,List.cons_append,List.nil_append] at run
  have index : mappedBytes (mapping a t) (a.b.pnInput .linuxRV) 8 = x := by
    rw [mappedWord (s := t) (m := bytes a u92) lo.fit rfl,bytes0,wordWritten]
  refine ⟨t,?_,⟨⟨fr.mem frame rfl,valid,dest,link,?_,?_,?_,index⟩,
    ⟨bank0,view0,?_,?_⟩,?_⟩⟩
  · unfold keysSendLog
    rw [e.entry];exact run
  · exact (((sp.storeKeep).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · rw [pnInputAddr]
    exact ((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).callKeep (by decide)
  · rw [pnOutputAddr]
    exact (word_set (n := 11) (validReg _ (by decide)) _).callKeep (by decide)
  · exact (((c.state.regKeep (by decide)).storeKeep.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact (((c.conn.regKeep (by decide)).storeKeep.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · unfold Across t u94 u93 u92 u91 callStep regStep storeStep stage
    simp [xreg,read_put_other,patch_regs]

end Quic.OnLossTimer.RISCV64
