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

def selectedSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 272, 4, []⟩,
   ⟨p.entry + 274, 2, [(.write, frameBase p + 128,8)]⟩,
   ⟨p.entry + 276, 4, []⟩,
   ⟨p.entry + 278, 2, []⟩,
   ⟨p.entry + 280, 4, []⟩]

theorem selectedSendScope (e : Loaded load a) :
    Scoped .linuxRV a.b (selectedSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 272) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 274) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 128,8) from .inr (frameStore e 128 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 276) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 278) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 280) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem selectedSend (e : Loaded load a) (z : SpaceEnv a)
    (c : Ready a s 272) (value : HasWord s 20 (x))
    (valid : Space.Registered.validIndex x) :
    ∃ t, Runs a (selectedSendLog a.b) s t ∧ Depart a .selected x s t := by
  have lo := e.geometry.pnInput
  have bank : Saved a (bytes a s) := c.bank
  have p103 := c.here
  rw [e.caller] at p103
  have rhs103 : HasWord s 20 (x) := value
  obtain ⟨r103,p104⟩ := one_add e p103 (by decide) (lhs := 0) (rhs := 20) (dst := 11)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs103 rfl
  rw [show (0 : Address) + (x) = x from BitVec.zero_add _] at r103 p104
  let u104 := regStep load.actualEntry 272 s 11 (x)
  change At (a := a) load u104 274 at p104
  have input : HasWord u104 11 x := word_set (validReg _ (by decide)) _
  have sp : HasWord u104 2 (frameBase a.b) := c.sp.regKeep (by decide)
  have wr : canWrite a.b (a.b.pnInput .linuxRV) 8 := ⟨by decide,lo.aligned,.inr lo.write⟩
  obtain ⟨r104,p105⟩ := one_store8 e p104 (by decide) (base := 2) (src := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ x _ sp input 128 rfl (pnInputAddr a.b).symm wr lo.aligned
  let u105 := storeStep load.actualEntry 274 u104 (a.physical (a.b.pnInput .linuxRV)) 8 (x.setWidth 64)
  change At (a := a) load u105 276 at p105
  obtain ⟨fr,bytes0⟩ := store_at e (s := u104) (c.framed.mem p104.frame rfl)
    p105.frame wr (w := x) (off := 274) rfl
  change bytes a u105 = written (bytes a s) _ _ at bytes0
  have bank0 := bank.store e (localInput e) x
  have view0 := c.view.stack e.geometry lo.read x
  rw [←bytes0] at bank0 view0
  have lhs105 : HasWord u105 2 (frameBase a.b) := sp.storeKeep
  obtain ⟨r105,p106⟩ := one_addi e p105 (by decide) (src := 2) (dst := 10) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs105 128 rfl
  let u106 := regStep load.actualEntry 276 u105 10 (frameBase a.b + 128)
  change At (a := a) load u106 278 at p106
  have lhs106 : HasWord u106 2 (frameBase a.b) := (sp.storeKeep).regKeep (by decide)
  obtain ⟨r106,p107⟩ := one_addi e p106 (by decide) (src := 2) (dst := 11) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs106 136 rfl
  let u107 := regStep load.actualEntry 278 u106 11 (frameBase a.b + 136)
  change At (a := a) load u107 280 at p107
  let t := callStep load.actualEntry 280 (a.b.child .space) u107
  obtain ⟨r107,dest,frame,link⟩ := one_call e p107 (by decide) rfl
    (-5640) rfl _ (target7 e) z.aligned
  have run := r103.append (r104.append (r105.append (r106.append (r107))))
  simp only [observe,e.width,reg2 sp,List.cons_append,List.nil_append] at run
  have index : mappedBytes (mapping a t) (a.b.pnInput .linuxRV) 8 = x := by
    rw [mappedWord (s := t) (m := bytes a u105) lo.fit rfl,bytes0,wordWritten]
  refine ⟨t,?_,⟨⟨fr.mem frame rfl,valid,dest,link,?_,?_,?_,index⟩,
    ⟨bank0,view0,?_,?_⟩,?_⟩⟩
  · unfold selectedSendLog
    rw [e.entry];exact run
  · exact (((sp.storeKeep).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · rw [pnInputAddr]
    exact ((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).callKeep (by decide)
  · rw [pnOutputAddr]
    exact (word_set (n := 11) (validReg _ (by decide)) _).callKeep (by decide)
  · exact (((c.state.regKeep (by decide)).storeKeep.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact (((c.conn.regKeep (by decide)).storeKeep.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · unfold Across t u107 u106 u105 u104 callStep regStep storeStep stage
    simp [xreg,read_put_other,patch_regs]

end Quic.OnLossTimer.RISCV64
