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

def probeSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 126, 2, []⟩,
   ⟨p.entry + 128, 4, [(.write, frameBase p + 128,8)]⟩,
   ⟨p.entry + 130, 2, []⟩,
   ⟨p.entry + 132, 4, []⟩,
   ⟨p.entry + 134, 4, []⟩]

theorem probeSendScope (e : Loaded load a) :
    Scoped .linuxRV a.b (probeSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 126) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b + 128,8) from .inr (frameStore e 128 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 130) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 134) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeSend (e : Loaded load a) (z : SpaceEnv a)
    (c : Ready a s 126) (value : HasWord s 18 (x))
    (valid : Space.Registered.validIndex x) :
    ∃ t, Runs a (probeSendLog a.b) s t ∧ Depart a .probe x s t := by
  have lo := e.geometry.pnInput
  have bank : Saved a (bytes a s) := c.bank
  have p50 := c.here
  rw [e.caller] at p50
  have rhs50 : HasWord s 18 (x) := value
  obtain ⟨r50,p51⟩ := one_add e p50 (by decide) (lhs := 0) (rhs := 18) (dst := 11)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs50 rfl
  rw [show (0 : Address) + (x) = x from BitVec.zero_add _] at r50 p51
  let u51 := regStep load.actualEntry 126 s 11 (x)
  change At (a := a) load u51 128 at p51
  have input : HasWord u51 11 x := word_set (validReg _ (by decide)) _
  have sp : HasWord u51 2 (frameBase a.b) := c.sp.regKeep (by decide)
  have wr : canWrite a.b (a.b.pnInput .linuxRV) 8 := ⟨by decide,lo.aligned,.inr lo.write⟩
  obtain ⟨r51,p52⟩ := one_store8 e p51 (by decide) (base := 2) (src := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ x _ sp input 128 rfl (pnInputAddr a.b).symm wr lo.aligned
  let u52 := storeStep load.actualEntry 128 u51 (a.physical (a.b.pnInput .linuxRV)) 8 (x.setWidth 64)
  change At (a := a) load u52 130 at p52
  obtain ⟨fr,bytes0⟩ := store_at e (s := u51) (c.framed.mem p51.frame rfl)
    p52.frame wr (w := x) (off := 128) rfl
  change bytes a u52 = written (bytes a s) _ _ at bytes0
  have bank0 := bank.store e (localInput e) x
  have view0 := c.view.stack e.geometry lo.read x
  rw [←bytes0] at bank0 view0
  have lhs52 : HasWord u52 2 (frameBase a.b) := sp.storeKeep
  obtain ⟨r52,p53⟩ := one_addi e p52 (by decide) (src := 2) (dst := 10) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs52 128 rfl
  let u53 := regStep load.actualEntry 130 u52 10 (frameBase a.b + 128)
  change At (a := a) load u53 132 at p53
  have lhs53 : HasWord u53 2 (frameBase a.b) := (sp.storeKeep).regKeep (by decide)
  obtain ⟨r53,p54⟩ := one_addi e p53 (by decide) (src := 2) (dst := 11) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs53 136 rfl
  let u54 := regStep load.actualEntry 132 u53 11 (frameBase a.b + 136)
  change At (a := a) load u54 134 at p54
  let t := callStep load.actualEntry 134 (a.b.child .space) u54
  obtain ⟨r54,dest,frame,link⟩ := one_call e p54 (by decide) rfl
    (-5494) rfl _ (target4 e) z.aligned
  have run := r50.append (r51.append (r52.append (r53.append (r54))))
  simp only [observe,e.width,reg2 sp,List.cons_append,List.nil_append] at run
  have index : mappedBytes (mapping a t) (a.b.pnInput .linuxRV) 8 = x := by
    rw [mappedWord (s := t) (m := bytes a u52) lo.fit rfl,bytes0,wordWritten]
  refine ⟨t,?_,⟨⟨fr.mem frame rfl,valid,dest,link,?_,?_,?_,index⟩,
    ⟨bank0,view0,?_,?_⟩,?_⟩⟩
  · unfold probeSendLog
    rw [e.entry];exact run
  · exact (((sp.storeKeep).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · rw [pnInputAddr]
    exact ((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).callKeep (by decide)
  · rw [pnOutputAddr]
    exact (word_set (n := 11) (validReg _ (by decide)) _).callKeep (by decide)
  · exact (((c.state.regKeep (by decide)).storeKeep.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact (((c.conn.regKeep (by decide)).storeKeep.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · unfold Across t u54 u53 u52 u51 callStep regStep storeStep stage
    simp [xreg,read_put_other,patch_regs]

end Quic.OnLossTimer.RISCV64
