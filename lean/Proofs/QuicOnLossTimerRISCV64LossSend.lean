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

def lossSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 34, 2, []⟩,
   ⟨p.entry + 36, 4, [(.write, frameBase p + 128,8)]⟩,
   ⟨p.entry + 38, 2, []⟩,
   ⟨p.entry + 40, 4, []⟩,
   ⟨p.entry + 42, 4, []⟩]

theorem lossSendScope (e : Loaded load a) :
    Scoped .linuxRV a.b (lossSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 34) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 128,8) from .inr (frameStore e 128 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 38) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 42) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossSend (e : Loaded load a) (z : SpaceEnv a)
    (c : Ready a s 34) (value : HasWord s 18 (x))
    (valid : Space.Registered.validIndex x) :
    ∃ t, Runs a (lossSendLog a.b) s t ∧ Depart a .loss x s t := by
  have lo := e.geometry.pnInput
  have bank : Saved a (bytes a s) := c.bank
  have p17 := c.here
  rw [e.caller] at p17
  have rhs17 : HasWord s 18 (x) := value
  obtain ⟨r17,p18⟩ := one_add e p17 (by decide) (lhs := 0) (rhs := 18) (dst := 11)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs17 rfl
  rw [show (0 : Address) + (x) = x from BitVec.zero_add _] at r17 p18
  let u18 := regStep load.actualEntry 34 s 11 (x)
  change At (a := a) load u18 36 at p18
  have input : HasWord u18 11 x := word_set (validReg _ (by decide)) _
  have sp : HasWord u18 2 (frameBase a.b) := c.sp.regKeep (by decide)
  have wr : canWrite a.b (a.b.pnInput .linuxRV) 8 := ⟨by decide,lo.aligned,.inr lo.write⟩
  obtain ⟨r18,p19⟩ := one_store8 e p18 (by decide) (base := 2) (src := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ x _ sp input 128 rfl (pnInputAddr a.b).symm wr lo.aligned
  let u19 := storeStep load.actualEntry 36 u18 (a.physical (a.b.pnInput .linuxRV)) 8 (x.setWidth 64)
  change At (a := a) load u19 38 at p19
  obtain ⟨fr,bytes0⟩ := store_at e (s := u18) (c.framed.mem p18.frame rfl)
    p19.frame wr (w := x) (off := 36) rfl
  change bytes a u19 = written (bytes a s) _ _ at bytes0
  have bank0 := bank.store e (localInput e) x
  have view0 := c.view.stack e.geometry lo.read x
  rw [←bytes0] at bank0 view0
  have lhs19 : HasWord u19 2 (frameBase a.b) := sp.storeKeep
  obtain ⟨r19,p20⟩ := one_addi e p19 (by decide) (src := 2) (dst := 10) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs19 128 rfl
  let u20 := regStep load.actualEntry 38 u19 10 (frameBase a.b + 128)
  change At (a := a) load u20 40 at p20
  have lhs20 : HasWord u20 2 (frameBase a.b) := (sp.storeKeep).regKeep (by decide)
  obtain ⟨r20,p21⟩ := one_addi e p20 (by decide) (src := 2) (dst := 11) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs20 136 rfl
  let u21 := regStep load.actualEntry 40 u20 11 (frameBase a.b + 136)
  change At (a := a) load u21 42 at p21
  let t := callStep load.actualEntry 42 (a.b.child .space) u21
  obtain ⟨r21,dest,frame,link⟩ := one_call e p21 (by decide) rfl
    (-5402) rfl _ (target0 e) z.aligned
  have run := r17.append (r18.append (r19.append (r20.append (r21))))
  simp only [observe,e.width,reg2 sp,List.cons_append,List.nil_append] at run
  have index : mappedBytes (mapping a t) (a.b.pnInput .linuxRV) 8 = x := by
    rw [mappedWord (s := t) (m := bytes a u19) lo.fit rfl,bytes0,wordWritten]
  refine ⟨t,?_,⟨⟨fr.mem frame rfl,valid,dest,link,?_,?_,?_,index⟩,
    ⟨bank0,view0,?_,?_⟩,?_⟩⟩
  · unfold lossSendLog
    rw [e.entry];exact run
  · exact (((sp.storeKeep).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · rw [pnInputAddr]
    exact ((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).callKeep (by decide)
  · rw [pnOutputAddr]
    exact (word_set (n := 11) (validReg _ (by decide)) _).callKeep (by decide)
  · exact (((c.state.regKeep (by decide)).storeKeep.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact (((c.conn.regKeep (by decide)).storeKeep.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · unfold Across t u21 u20 u19 u18 callStep regStep storeStep stage
    simp [xreg,read_put_other,patch_regs]

end Quic.OnLossTimer.RISCV64
